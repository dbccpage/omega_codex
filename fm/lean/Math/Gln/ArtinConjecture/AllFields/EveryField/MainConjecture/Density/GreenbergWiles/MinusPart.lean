import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.GreenbergWiles.Count
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.GreenbergWiles.RealPlaces
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Selmer.Dimensions
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.MC.ParallelDensity.GreenbergWilesCount
open ArtinSoluble ArtinSoluble.PoitouTate₃ Module Filter

variable {p : ℕ} [Fact p.Prime] {D : Setting p}

open Classical in
def chi (D : Setting p) (a : 𝔾 p) : ZMod p := if a ∈ D.k then 1 else -1

theorem chi_sq (a : 𝔾 p) : chi D a * chi D a = 1 := by unfold chi; split_ifs <;> ring

theorem chi_one : chi D (1 : 𝔾 p) = 1 := by unfold chi; exact if_pos (one_mem _)

theorem chi_of_mem {a : 𝔾 p} (h : a ∈ D.k) : chi D a = 1 := by unfold chi; exact if_pos h

theorem chi_of_notMem {a : 𝔾 p} (h : a ∉ D.k) : chi D a = -1 := by unfold chi; exact if_neg h

theorem chi_mul_of_mem {a j : 𝔾 p} (hj : j ∈ D.k) : chi D (a * j) = chi D a := by
  by_cases h : a ∈ D.k
  · rw [chi_of_mem h, chi_of_mem (mul_mem h hj)]
  · rw [chi_of_notMem h, chi_of_notMem (fun h' => h (by simpa using mul_mem h' (inv_mem hj)))]

theorem mem_k_mul {a b : 𝔾 p} (ha : a ∈ D.F) (hb : b ∈ D.F) : a * b ∈ D.k ↔ (a ∈ D.k ↔ b ∈ D.k) := by
  have e := Subgroup.mul_mem_iff_of_index_two (H := (D.E.E : Subgroup (𝔾 p))) D.E.index_eq (a := a) (b := b)
  rw [mem_k, mem_k, mem_k]
  simp only [ha, hb, mul_mem ha hb, true_and]
  exact e

theorem chi_mul {a b : 𝔾 p} (ha : a ∈ D.F) (hb : b ∈ D.F) : chi D (a * b) = chi D a * chi D b := by
  have key := mem_k_mul (D := D) ha hb
  by_cases h1 : a ∈ D.k <;> by_cases h2 : b ∈ D.k
  · rw [chi_of_mem (key.2 (iff_of_true h1 h2)), chi_of_mem h1, chi_of_mem h2, one_mul]
  · rw [chi_of_notMem (fun h => h2 ((key.1 h).1 h1)), chi_of_mem h1, chi_of_notMem h2, one_mul]
  · rw [chi_of_notMem (fun h => h1 ((key.1 h).2 h2)), chi_of_notMem h1, chi_of_mem h2, mul_one]
  · rw [chi_of_mem (key.2 (iff_of_false h1 h2)), chi_of_notMem h1, chi_of_notMem h2]; ring

def rC (D : Setting p) (a : 𝔾 p) : ZMod p →+ ZMod p := AddMonoidHom.mulLeft (chi D a)

def rW (D : Setting p) (a : 𝔾 p) : ZMod p →+ ZMod p := AddMonoidHom.mulLeft (chi D a * om (eps p a : ℤ_[p]))

theorem rC_apply (a : 𝔾 p) (y : ZMod p) : rC D a y = chi D a * y := rfl
theorem twistedCyclotomicRep_apply (a : 𝔾 p) (y : ZMod p) : rW D a y = chi D a * om (eps p a : ℤ_[p]) * y := rfl

theorem om_eps_map_mul (a b : 𝔾 p) : om (eps p (a * b) : ℤ_[p]) = om (eps p a : ℤ_[p]) * om (eps p b : ℤ_[p]) := by
  rw [map_mul, Units.val_mul, reductionModP_mul]

theorem exists_N (D : Setting p) : ∃ N : OpenNormalSubgroup (𝔾 p), ∀ g ∈ N, g ∈ D.k ∧ om (eps p g : ℤ_[p]) = 1 := by
  have hc : Continuous fun g : (⊤ : Subgroup (𝔾 p)) => PadicInt.toZModPow (p := p) 1 (eps p g : ℤ_[p]) :=
    Model.continuous_epsMod (Model.continuous_epsOn (K := ⊤)) 1
  have e : {g : (⊤ : Subgroup (𝔾 p)) | (g : 𝔾 p) ∈ D.k ∧ om (eps p g : ℤ_[p]) = 1} =
      (Subtype.val ⁻¹' (D.k : Set (𝔾 p))) ∩
        (fun g : (⊤ : Subgroup (𝔾 p)) => PadicInt.toZModPow (p := p) 1 (eps p g : ℤ_[p])) ⁻¹' {x | (x.val : ZMod p) = 1} := rfl
  have hV : {g : (⊤ : Subgroup (𝔾 p)) | (g : 𝔾 p) ∈ D.k ∧ om (eps p g : ℤ_[p]) = 1} ∈ nhds (1 : (⊤ : Subgroup (𝔾 p))) := by
    refine IsOpen.mem_nhds ?_ ⟨one_mem _, by simp [reductionModP_one]⟩
    rw [e]
    exact (D.k.isOpen.preimage continuous_subtype_val).inter ((isOpen_discrete _).preimage hc)
  obtain ⟨N, hN⟩ := Model.exists_normal_sub hV
  exact ⟨N, fun g hg => hN ⟨g, trivial⟩ hg⟩

theorem sm1_rC_holds (D : Setting p) : IsContinuousCochain1 (rC D) := by
  obtain ⟨N, hN⟩ := exists_N D
  refine ⟨N, fun a j hj => ?_⟩
  ext y
  rw [rC_apply, rC_apply, chi_mul_of_mem (hN j hj).1]

theorem sm1_rW_holds (D : Setting p) : IsContinuousCochain1 (rW D) := by
  obtain ⟨N, hN⟩ := exists_N D
  refine ⟨N, fun a j hj => ?_⟩
  ext y
  rw [twistedCyclotomicRep_apply, twistedCyclotomicRep_apply, chi_mul_of_mem (hN j hj).1, om_eps_map_mul, (hN j hj).2, mul_one]

theorem isDualF (D : Setting p) :
    PoitouTate₃.IsDual (epsL p) (D.F : Subgroup (𝔾 p)) (rC D) (rW D) (AddMonoidHom.mul : ZMod p →+ ZMod p →+ ZMod p) where
  left := ⟨inferInstance, pTorsion_zmod, sm1_rC_holds D, ⟨fun m => by rw [rC_apply, chi_one, one_mul],
    fun a ha b hb m => by rw [rC_apply, rC_apply, rC_apply, chi_mul ha hb, mul_assoc]⟩⟩
  right := ⟨inferInstance, pTorsion_zmod, sm1_rW_holds D, ⟨fun m => by rw [twistedCyclotomicRep_apply, chi_one, map_one, Units.val_one, reductionModP_one]; ring,
    fun a ha b hb m => by rw [twistedCyclotomicRep_apply, twistedCyclotomicRep_apply, twistedCyclotomicRep_apply, chi_mul ha hb, om_eps_map_mul]; ring⟩⟩
  tors := pTorsion_zmod
  cyclic := inferInstance
  equiv g _ x y := by
    have t : ArtinSoluble.PoitouTate₃.tw (epsL p) (ZMod p) g (x * y) = om (eps p g : ℤ_[p]) * (x * y) := padicMul_eq_reductionModP_mul _ _
    simp only [AddMonoidHom.mul_apply, rC_apply, twistedCyclotomicRep_apply, t]
    linear_combination (om (eps p g : ℤ_[p]) * x * y) * chi_sq (D := D) g
  sepLeft x h := by simpa using h 1
  sepRight y h := by simpa using h 1


def Ram (D : Setting p) : Set (Place p) := {w | ∃ g ∈ w.I, g ∈ D.F ∧ g ∉ D.k}

theorem isPrimeSet_Ram (D : Setting p) : IsPrimeSet (D.F : Subgroup (𝔾 p)) (Ram D) := by
  obtain ⟨S₀, h₀, hI⟩ := LimitField.exists_level D.k
  refine ⟨fun g hg w ⟨x, hx, hxF, hxk⟩ => ⟨g * x * g⁻¹, ?_, ?_, ?_⟩, h₀.finite.subset (Set.image_mono fun w ⟨x, hx, _, hxk⟩ => ?_)⟩
  · rw [Place.mem_I_smul]; simpa [mul_assoc] using hx
  · exact mul_mem (mul_mem hg hxF) (inv_mem hg)
  · intro h; apply hxk
    have := D.galois_k.conj_mem g⁻¹ (inv_mem hg) _ h
    simpa [mul_assoc] using this
  · by_contra hw; exact hxk (hI w hw hx)

theorem ev_real (D : Setting p) : ∀ᶠ i in ApproximationUltrafilter p, ∀ g : GQ, g * Qb.conj * g⁻¹ ∈ fld (D.F : Subgroup (𝔾 p)) i := by
  refine eventually_approximationUltrafilter_of <| (ev_le D.F).mono fun N l => ?_
  exact los fun s => (seq_mem_fld l (s * (fun _ => Qb.conj) * s⁻¹)).2 (by rw [map_mul, map_mul, map_inv]; exact D.real _)

theorem ev_complex {K : LimitField p} (hK : TotallyComplex K.toSubgroup) :
    ∀ᶠ i in ApproximationUltrafilter p, ∀ g : GQ, g * Qb.conj * g⁻¹ ∉ fld K.toSubgroup i := by
  refine eventually_approximationUltrafilter_of <| (ev_le K).mono fun N l => ?_
  exact los fun s => Ultrafilter.eventually_not.2 fun h => hK (ofSeq p s) (by
    have := (seq_mem_fld l (s * (fun _ => Qb.conj) * s⁻¹)).1 h
    rwa [map_mul, map_mul, map_inv] at this)

theorem ev_sub (K : LimitField p) : ∀ᶠ i : ArtinSoluble.PoitouTate₃.Idx p in ApproximationUltrafilter p, (i.1.toOpenSubgroup : Subgroup (𝔾 p)) ≤ K.toSubgroup :=
  eventually_approximationUltrafilter_of <| (ev_le K).mono fun N hN => .of_forall fun _ => hN

theorem card_neg_fixed (odd : p ≠ 2) {x : ZMod p} (hx : x = -1) : Nat.card {m : ZMod p // x * m = m} = 1 := by
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨0, by simp⟩, fun ⟨m, hm⟩ => Subtype.ext ?_⟩
  rw [hx] at hm
  have : (2 : ZMod p) * m = 0 := by linear_combination -hm
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (two_ne_zero' odd)
  · exact h

theorem eventually_archimedean_term_eq_one (D : Setting p) : ∀ᶠ i in ApproximationUltrafilter p,
    GreenbergWiles₃.ar (fld (D.F : Subgroup (𝔾 p)) i) (GreenbergWiles₃.res (fld (D.F : Subgroup (𝔾 p)) i) fun x => rW D (sec i x)) = 1 := by
  filter_upwards [ev_isDual (sub_fld D.F) (sm1_rC_holds D).app (sm1_rW_holds D).app (isDualF D), ev_real D, ev_complex D.complex_k,
    ev_sub D.k] with i d hr hc hl
  have : Finite (GQ ⧸ fld (D.F : Subgroup (𝔾 p)) i) := Subgroup.quotient_finite_of_isOpen _ (isOpen_fld _ i)
  have := Fintype.ofFinite (GQ ⧸ fld (D.F : Subgroup (𝔾 p)) i)
  rw [GreenbergWiles₃.archimedeanFactor_totallyReal D.B.odd hr d]
  refine Finset.prod_eq_one fun x _ => ?_
  have hy : (GreenbergWiles₃.sec x)⁻¹ * Qb.conj * GreenbergWiles₃.sec x ∉ fld (D.k : Subgroup (𝔾 p)) i := by simpa using hc (GreenbergWiles₃.sec x)⁻¹
  have hs : sec i ((GreenbergWiles₃.sec x)⁻¹ * Qb.conj * GreenbergWiles₃.sec x) ∉ D.k := fun h => hy ((mem_fld hl (mk_sec i _).symm).2 h)
  exact card_neg_fixed D.B.odd (chi_of_notMem hs)

theorem res_cyc {ρ : 𝔾 p → ZMod p →+ ZMod p} {H : Subgroup (𝔾 p)} {J : Set (𝔾 p)} {ι' : Type} {Dv : ι' → Subgroup (𝔾 p)}
    {Z' : Finset ι'} {f : H → ZMod p} (hf : f ∈ resSet H (SelmerCocycles₃ ρ H J Dv Z')) (a b : H) : f (a * b) = f a + ρ a (f b) := by
  obtain ⟨h, hs, rfl⟩ := hf
  exact hs.1.2 a a.2 b b.2

section Main
variable {S : D.K.Lev} {A : D.Cls}

theorem isReps_markedPlace (M : Mark D S) : IsReps (D.F : Subgroup (𝔾 p)) S.set (bs M) where
  mem := markedPlace_mem M
  surj w hw := by
    by_cases hp : w ∈ pPlaces p
    · obtain ⟨i, g, hg, e⟩ := M.wild.surj w hp; exact ⟨.inl i, g, hg, e⟩
    · obtain ⟨i, g, hg, e⟩ := M.tame.surj w ⟨hw, hp⟩; exact ⟨.inr i, g, hg, e⟩
  inj := index_eq_of_smul_markedPlace_eq M

theorem isLevel_F (M : Mark D S) : ArtinSoluble.IsLevel (D.F : Subgroup (𝔾 p)) S.set :=
  ⟨⟨M.stable, S.isLevel.finite⟩, S.isLevel.pPlaces_subset⟩

theorem relIndex_k_F (D : Setting p) : (D.k : Subgroup (𝔾 p)).relIndex (D.F : Subgroup (𝔾 p)) = 2 := by
  have e1 : (D.k : Subgroup (𝔾 p)).relIndex (D.F : Subgroup (𝔾 p)) = (D.E.E : Subgroup (𝔾 p)).relIndex (D.F : Subgroup (𝔾 p)) :=
    Subgroup.inf_relIndex_left (D.F : Subgroup (𝔾 p)) (D.E.E : Subgroup (𝔾 p))
  have : (D.E.E : Subgroup (𝔾 p)).Normal := Subgroup.normal_of_index_eq_two D.E.index_eq
  have hd := Subgroup.relIndex_dvd_index_of_normal (D.E.E : Subgroup (𝔾 p)) (D.F : Subgroup (𝔾 p))
  rw [D.E.index_eq] at hd
  rcases (Nat.dvd_prime Nat.prime_two).1 hd with h | h
  · exact absurd (Subgroup.relIndex_eq_one.1 h D.c_mem) (by simpa using D.E.complex 1)
  · rw [e1, h]

def IsMinus (D : Setting p) (T : Set (Place p)) (η : ↥(D.k : Subgroup (𝔾 p)) → ZMod p) : Prop :=
  ((∀ a b, η (a * b) = η a + η b) ∧ IsLocallyConstant η ∧ ∀ w ∉ T, ∀ a : ↥(D.k : Subgroup (𝔾 p)), ↑a ∈ w.I → η a = 0) ∧
    ∀ a b : ↥(D.k : Subgroup (𝔾 p)), (b : 𝔾 p) = complexConjugation p * a * (complexConjugation p)⁻¹ → η b = -η a

theorem card_minus_ge (lev : D.IsLevel A.set S) (M : Mark D S) :
    p ^ (Fintype.card M.U + Fintype.card M.V + Fintype.card M.Q) ≤ Nat.card {η // IsMinus D S.set η} := by
  classical
  set F : Subgroup (𝔾 p) := (D.F : Subgroup (𝔾 p)) with hF
  set K : Subgroup (𝔾 p) := (D.k : Subgroup (𝔾 p)) with hK
  have hkF : K ≤ F := D.k_le_F
  have hS' : ArtinSoluble.IsLevel F (S.set ∪ Ram D) := (isLevel_F M).union (isPrimeSet_Ram D)
  obtain ⟨n, r, hr⟩ := (hS'.toIsPrimeSet.diff M.stable).exists_reps
  have hv' : IsReps F (S.set ∪ Ram D) (Sum.elim (bs M) r) :=
    Selmer.reps_sum M.stable Set.subset_union_left (isReps_markedPlace M) hr
  set v' := Sum.elim (bs M) r with hv'def
  have hcov : ∀ w, (∀ i, ∀ g ∈ F, g • v' i ≠ w) → w ∉ S.set ∪ Ram D := fun w hw h => by
    obtain ⟨i, g, hg, e⟩ := hv'.surj w h; exact hw i g hg e
  have hout : ∀ j ∈ Out F v', j ∈ D.k ∧ eps p j = 1 := by
    rintro j ⟨hjF, w, hw, hjI⟩
    have hnot := hcov w hw
    exact ⟨by_contra fun hjk => hnot (Or.inr ⟨j, hjI, hjF, hjk⟩),
      Place.eps_eq_one_of_mem_I (fun hp => hnot (Or.inl (S.isLevel.pPlaces_subset hp))) hjI⟩
  have hinOut : ∀ (a : 𝔾 p) (w : Place p), a ∈ F → w ∉ S.set ∪ Ram D → a ∈ w.I → a ∈ Out F v' := fun a w ha hw hI =>
    ⟨ha, w, fun i g hg e => hw (e ▸ hS'.toIsPrimeSet.stable g hg _ (hv'.mem i)), hI⟩
  have u : Triv (rC D) (Out F v') := fun j hj m => by rw [rC_apply, chi_of_mem (hout j hj).1, one_mul]
  have u' : Triv (rW D) (Out F v') := fun j hj m => by
    rw [twistedCyclotomicRep_apply, chi_of_mem (hout j hj).1, (hout j hj).2, Units.val_one, reductionModP_one]; ring
  set Z : Finset ((M.V ⊕ M.Q) ⊕ Fin n) := Finset.univ.map Function.Embedding.inr with hZ
  have memZ : ∀ x, x ∈ Z ↔ ∃ r', x = Sum.inr r' := fun x => by cases x <;> simp [hZ]
  have W := wilesR D.B.odd hS' hv' (isDualF D) u u' Z (eventually_archimedean_term_eq_one D)
  have h1 : ∏ k ∈ Z, Nat.card (H0 (rC D) ((v' k).D ⊓ F)) = 1 := by
    refine Finset.prod_eq_one fun x hx => ?_
    obtain ⟨r', rfl⟩ := (memZ x).1 hx
    obtain ⟨g, hgI, hgF, hgk⟩ : r r' ∈ Ram D := (hr.mem r').1.resolve_left (hr.mem r').2
    rw [Nat.card_eq_one_iff_exists]
    refine ⟨⟨0, fun a _ => map_zero _⟩, fun ⟨m, hm⟩ => Subtype.ext ?_⟩
    have := hm g ⟨(r r').I_le_D hgI, hgF⟩
    rw [rC_apply, chi_of_notMem hgk] at this
    have h2m : (2 : ZMod p) * m = 0 := by linear_combination -this
    exact (mul_eq_zero.1 h2m).resolve_left (two_ne_zero' D.B.odd)
  have h2 : ∑ k ∈ Z, Dual.pDeg F (v' k) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    obtain ⟨r', rfl⟩ := (memZ x).1 hx
    simp only [Dual.pDeg]
    exact if_neg fun hp => (hr.mem r').2 (S.isLevel.pPlaces_subset hp)
  have h3 : ∏ k ∈ Zᶜ, Nat.card (H0 (rW D) ((v' k).D ⊓ F)) = p ^ (Fintype.card M.V + Fintype.card M.Q) := by
    have : ∀ x ∈ Zᶜ, Nat.card (H0 (rW D) ((v' x).D ⊓ F)) = p := fun x hx => by
      rcases x with i | r'
      · have hall : H0 (rW D) ((v' (Sum.inl i)).D ⊓ F) = Set.univ := Set.eq_univ_of_forall fun m a ha => by
          have hak := mem_of_mem_markedPlace_decomposition lev M i a ha.2 ha.1
          rw [twistedCyclotomicRep_apply, chi_of_mem hak, om_eq_one_of_dvd_sub_one (dvd_eps_sub_one_of_mem_bs lev M i a ha.2 ha.1)]; ring
        rw [hall, Nat.card_univ, Nat.card_zmod]
      · exact absurd ((memZ _).2 ⟨r', rfl⟩) (Finset.mem_compl.1 hx)
    rw [Finset.prod_congr rfl this, Finset.prod_const]
    congr 1
    rw [Finset.card_compl, hZ, Finset.card_map, Finset.card_univ, Fintype.card_sum, Fintype.card_sum]; omega
  have h5 : F.index = Fintype.card M.U := by
    rw [card_U M, ← Subgroup.relIndex_mul_index hkF, relIndex_k_F D, Nat.mul_div_cancel_left _ two_pos]
  have resC : ∀ h ∈ SelmerCocycles₃ (rC D) F (Out F v') (fun k => (v' k).D ⊓ F) Z, IsMinus D S.set (fun a : K => h a) := by
    rintro h ⟨⟨⟨N, hN⟩, hc⟩, hJ, hB⟩
    have cyc : ∀ a ∈ F, ∀ b ∈ F, h (a * b) = h a + chi D a * h b := fun a ha b hb => by rw [hc a ha b hb, rC_apply]
    have h1' : h 1 = 0 := by
      have := cyc 1 (one_mem _) 1 (one_mem _)
      rw [mul_one, chi_one, one_mul] at this
      linear_combination -this
    have hinv : ∀ g ∈ F, h g + chi D g * h g⁻¹ = 0 := fun g hg => by rw [← cyc g hg _ (inv_mem hg), mul_inv_cancel, h1']
    refine ⟨⟨fun a b => ?_, ?_, fun w hw a ha => ?_⟩, fun a b e => ?_⟩
    · show h (a.1 * b.1) = h a.1 + h b.1
      rw [cyc a (hkF a.2) b (hkF b.2), chi_of_mem a.2, one_mul]
    · refine (IsLocallyConstant.iff_exists_open _).2 fun a => ⟨(fun b : K => ((a⁻¹ * b : K) : 𝔾 p)) ⁻¹' N,
        N.isOpen.preimage (by fun_prop), by simp, fun b hb => ?_⟩
      have := hN a (a⁻¹ * b : K) hb
      simpa using this
    · by_cases hw' : w ∈ S.set ∪ Ram D
      · obtain ⟨x, g, hg, e⟩ := hv'.surj w hw'
        rcases x with i | r'
        · exact absurd (e ▸ M.stable g hg _ (markedPlace_mem M i)) hw
        · obtain ⟨m, hm⟩ := hB (Sum.inr r') ((memZ _).2 ⟨r', rfl⟩)
          have hxI : g⁻¹ * a * g ∈ (v' (Sum.inr r')).I := by rw [← Place.mem_I_smul, e]; exact ha
          have hxF : g⁻¹ * a * g ∈ F := mul_mem (mul_mem (inv_mem hg) (hkF a.2)) hg
          have hxk : g⁻¹ * a * g ∈ D.k := by simpa using D.galois_k.conj_mem g⁻¹ (inv_mem hg) a a.2
          have hx0 : h (g⁻¹ * a * g) = 0 := by
            rw [hm _ ⟨(v' (Sum.inr r')).I_le_D hxI, hxF⟩, rC_apply, chi_of_mem hxk, one_mul, sub_self]
          have ea : h a = h (g * (g⁻¹ * a * g) * g⁻¹) := by congr 1; group
          have e1 := cyc _ (mul_mem hg hxF) _ (inv_mem hg)
          have e2 := cyc _ hg _ hxF
          rw [chi_mul hg hxF, chi_of_mem hxk, mul_one] at e1
          show h a = 0
          rw [ea]
          linear_combination e1 + e2 + chi D g * hx0 + hinv g hg
      · exact hJ a (hinOut a w (hkF a.2) hw' ha)
    · have hc0 : complexConjugation p ∈ F := D.c_mem
      have eb : h b = h (complexConjugation p * (a * (complexConjugation p)⁻¹)) := by rw [e, mul_assoc]
      have e1 := cyc _ hc0 _ (mul_mem (hkF a.2) (inv_mem hc0))
      have e2 := cyc _ (hkF a.2) _ (inv_mem hc0)
      have e3 := hinv _ hc0
      rw [chi_of_notMem D.c_notMem] at e1 e3
      rw [chi_of_mem a.2] at e2
      show h b = -h a
      rw [eb]
      linear_combination e1 - e2 + e3
  have resW : ∀ h ∈ SelmerCocycles₃ (rW D) F (Out F v') (fun k => (v' k).D ⊓ F) Zᶜ,
      (fun a : K => h a) ∈ Dual.Z1S (mu K) (S.set ∪ Ram D) := by
    rintro h ⟨⟨⟨N, hN⟩, hc⟩, hJ, hB⟩
    refine ⟨⟨⟨N, fun a u _ _ hu => hN a u hu⟩, fun a b _ _ => ?_⟩, fun w hw a ha => hJ a (hinOut a w (hkF a.2) hw ha)⟩
    show h (a.1 * b.1) = h a.1 + mu K a (h b.1)
    rw [hc a (hkF a.2) b (hkF b.2), twistedCyclotomicRep_apply, mu_apply, chi_of_mem a.2, one_mul]
  have hcF : complexConjugation p ∈ F := D.c_mem
  have ext : ∀ {ρ : 𝔾 p → ZMod p →+ ZMod p} {Z' : Finset ((M.V ⊕ M.Q) ⊕ Fin n)} {f f' : F → ZMod p},
      f ∈ resSet F (SelmerCocycles₃ ρ F (Out F v') (fun k => (v' k).D ⊓ F) Z') →
      f' ∈ resSet F (SelmerCocycles₃ ρ F (Out F v') (fun k => (v' k).D ⊓ F) Z') →
      (∀ a : K, f ⟨a, hkF a.2⟩ = f' ⟨a, hkF a.2⟩) → f ⟨_, hcF⟩ = f' ⟨_, hcF⟩ → f = f' := by
    intro ρ Z' f f' hf hf' ek ec
    funext b
    by_cases hb : (b : 𝔾 p) ∈ D.k
    · exact ek ⟨b, hb⟩
    · have hb' : (complexConjugation p)⁻¹ * b ∈ K :=
        (mem_k_mul (D := D) (inv_mem hcF) b.2).2 (iff_of_false (fun h => D.c_notMem (by simpa using inv_mem h)) hb)
      have e : b = ⟨_, hcF⟩ * ⟨_, hkF hb'⟩ := Subtype.ext (by simp)
      rw [e, res_cyc hf, res_cyc hf', ec, ek ⟨_, hb'⟩]

  have finMinus : Finite {η // IsMinus D S.set η} := by
    have := Dual.finite_Z1S (isDual K).left (isLevel_k M).toIsPrimeSet (S := S.set)
    exact Finite.of_injective (fun η : {η // IsMinus D S.set η} =>
      (⟨η.1, (mem_cocycles_trivial_iff η.1).2 η.2.1⟩ : Dual.Z1S (triv K) S.set)) fun a b e => Subtype.ext (by simpa using congrArg Subtype.val e)
  have hS'k : IsPrimeSet (D.k : Subgroup (𝔾 p)) (S.set ∪ Ram D) := hS'.toIsPrimeSet.mono hkF
  have finW : Finite (resSet F (SelmerCocycles₃ (rW D) F (Out F v') (fun k => (v' k).D ⊓ F) Zᶜ)) := by
    have := Dual.finite_Z1S (isDual K).right hS'k
    refine Finite.of_injective (fun f : resSet F (SelmerCocycles₃ (rW D) F (Out F v') (fun k => (v' k).D ⊓ F) Zᶜ) =>
      ((⟨fun a : K => f.1 ⟨a, hkF a.2⟩, by
          obtain ⟨h, hs, e⟩ := f.2
          have hfun : (fun a : K => f.1 ⟨a, hkF a.2⟩) = fun a : K => h a := funext fun a => by rw [← e]
          rw [hfun]; exact resW h hs⟩ : Dual.Z1S (mu K) (S.set ∪ Ram D)), f.1 ⟨_, hcF⟩)) ?_
    intro f f' e
    exact Subtype.ext (ext f.2 f'.2 (fun a => congrFun (congrArg Subtype.val (congrArg Prod.fst e)) a) (congrArg Prod.snd e))
  obtain ⟨g0, hg0, e0⟩ := D.eps_onto (-1)
  have hg0k : g0 ∈ D.k := D.L₀_le_k hg0
  have hg0F : g0 ∈ F := hkF hg0k
  have cobW : ∀ y : ZMod p, (fun a => rW D a y - y) ∈ SelmerCocycles₃ (rW D) F (Out F v') (fun k => (v' k).D ⊓ F) Zᶜ := fun y => by
    obtain ⟨N, hN⟩ := sm1_rW_holds D
    refine ⟨⟨⟨N, fun a j hj => by simp only; rw [hN a j hj]⟩, fun a ha b hb => ?_⟩, fun j hj => by show rW D j y - y = 0; rw [u' j hj, sub_self],
      fun i _ => ⟨y, fun a _ => rfl⟩⟩
    show rW D (a * b) y - y = (rW D a y - y) + rW D a (rW D b y - y)
    rw [(isDualF D).right.act.mul a ha b hb y, map_sub]; ring
  have h4 : p ≤ Nat.card (resSet F (SelmerCocycles₃ (rW D) F (Out F v') (fun k => (v' k).D ⊓ F) Zᶜ)) := by
    have om0 : om (eps p g0 : ℤ_[p]) = -1 := by rw [e0, Units.val_neg, Units.val_one, reductionModP_neg_one]
    have hi := Nat.card_le_card_of_injective (fun y : ZMod p => (⟨fun a : F => rW D a y - y, ⟨_, cobW y, rfl⟩⟩ :
        resSet F (SelmerCocycles₃ (rW D) F (Out F v') (fun k => (v' k).D ⊓ F) Zᶜ))) (fun y y' e => by
      have := congrFun (congrArg Subtype.val e) ⟨g0, hg0F⟩
      simp only [twistedCyclotomicRep_apply, chi_of_mem hg0k, om0] at this
      have h2 : (2 : ZMod p) * (y - y') = 0 := by linear_combination -this
      exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (two_ne_zero' D.B.odd)))
    rwa [Nat.card_zmod] at hi
  have h6 : Nat.card (resSet F (SelmerCocycles₃ (rC D) F (Out F v') (fun k => (v' k).D ⊓ F) Z)) ≤
      Nat.card {η // IsMinus D S.set η} * p := by
    have hi := Nat.card_le_card_of_injective (fun f : resSet F (SelmerCocycles₃ (rC D) F (Out F v') (fun k => (v' k).D ⊓ F) Z) =>
      ((⟨fun a : K => f.1 ⟨a, hkF a.2⟩, by
          obtain ⟨h, hs, e⟩ := f.2
          have hfun : (fun a : K => f.1 ⟨a, hkF a.2⟩) = fun a : K => h a := funext fun a => by rw [← e]
          rw [hfun]; exact resC h hs⟩ : {η // IsMinus D S.set η}), f.1 ⟨_, hcF⟩))
      (fun f f' e => Subtype.ext (ext f.2 f'.2 (fun a => congrFun (congrArg Subtype.val (congrArg Prod.fst e)) a) (congrArg Prod.snd e)))
    rwa [Nat.card_prod, Nat.card_zmod] at hi
  rw [← hF] at W
  rw [h1, h2, h3, h5, Nat.card_zmod, pow_zero, mul_one, mul_one, mul_one] at W
  have key : p ^ (Fintype.card M.U + Fintype.card M.V + Fintype.card M.Q) * p ≤ Nat.card {η // IsMinus D S.set η} * p := by
    calc p ^ (Fintype.card M.U + Fintype.card M.V + Fintype.card M.Q) * p
        = p ^ Fintype.card M.U * (p * p ^ (Fintype.card M.V + Fintype.card M.Q)) := by ring
      _ ≤ p ^ Fintype.card M.U * (Nat.card (resSet F (SelmerCocycles₃ (rW D) F (Out F v') (fun k => (v' k).D ⊓ F) Zᶜ)) *
          p ^ (Fintype.card M.V + Fintype.card M.Q)) := by gcongr
      _ = _ := W.symm
      _ ≤ _ := h6
  exact Nat.le_of_mul_le_mul_right key (Fact.out : p.Prime).pos

end Main

end ArtinAllFields.EF.MC.ParallelDensity.GreenbergWilesCount
