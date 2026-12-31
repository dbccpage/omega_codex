import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Filling.ArithmeticDefs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Filling.Topology
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.ZetaChangeOfLevel
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.SelmerDeterminant
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.SelmerAtPoints
import Gln.ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.Rank
noncomputable section
namespace ArtinAllFields.EisensteinLadder.FlagFilling.ScalarSelmerTopology
open ArtinSoluble Gal IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O A R k : Type} [CommRing O] [CommRing A] [CA.IsCNL A]
  [CommRing R] [Algebra A R] [Field k] [Algebra A k] {n : ℕ} {S : F.Lev} {x : Pt O (S.Tor (n + 1)) R} {i l : Fin (n + 1)}

theorem eq_one_of_deep {v : F.Prime} (hv : v.place.IsDeep F.G) {a : v.H} (ha : IsOfFinOrder a) : a = 1 := by
  obtain ⟨⟨w, τ, φ⟩, rfl : w = _, hq⟩ := hv.1.exists_marked F.K
  obtain ⟨f : v.D →ₜ* _, -, -, hf⟩ := Marked.IsDeep.exists_coords (K := F.K) ⟨hq, hv⟩
  have : IsFiniteZpModule p (Multiplicative (ℤ_[p] × ℤ_[p])) := IsFiniteZpModule.prod (G := Multiplicative ℤ_[p]) (H := Multiplicative ℤ_[p])
  obtain ⟨δ, hδ⟩ := Cl.exists_lift (S := Set.univ) (fun b hb =>
    (not_forall.1 (mt IsFiniteZpModule.eq_one hb)).imp fun U h => ⟨h, IsFiniteZpModule.exists_pow_mem U⟩) f fun _ h => (h trivial).elim
  obtain ⟨m, hm⟩ := IsFiniteZpModule.exists_pow_eq_one ha
  obtain ⟨g, rfl⟩ := toCl_surjective _ _ a
  refine IsFiniteZpModule.eq_one fun U => ?_
  obtain ⟨V, hV, le⟩ := (mem_nhds_induced Subtype.val (1 : v.D) _).1
    (U.comap (toCl v.D Set.univ).toMonoidHom (toCl v.D Set.univ).continuous).mem_nhds_one
  obtain ⟨M, hM⟩ := GaloisSeq.exists_field_subset hV
  obtain ⟨r, hr, mem⟩ := hf g ((hδ g).symm.trans (δ.toMonoidHom.isOfFinOrder ha).eq_one') M.field
  refine (QuotientGroup.eq_one_iff (N := U.toSubgroup) _).1
    ((pow_eq_one_iff_of_coprime (((Fact.out : p.Prime).coprime_iff_not_dvd.2 hr).pow_left m)).1 ⟨?_, ?_⟩)
  · rw [← QuotientGroup.mk_pow, hm]; rfl
  · rw [← QuotientGroup.mk_pow, ← map_pow, QuotientGroup.eq_one_iff]; exact le (a := g ^ r) (hM mem)

theorem lin_eq (ρ : MatRep F.G Unit R) (g v) : ρ.lin g v = fun _ => ρ g () () * v () := by
  ext; simp [Matrix.mulVec]

theorem localInv_eq {ρ : MatRep F.G Unit k} {w : Place p} (h : ∃ g : F.G, ↑g ∈ w.D ∧ ρ g () () ≠ 1) : localInv ρ.lin w = ⊥ := by
  obtain ⟨g, hg, ne⟩ := h
  exact eq_bot_iff.2 fun v hv => funext fun _ => eq_zero_of_mul_eq_self_left ne (congrFun ((lin_eq ρ g v).symm.trans (hv g hg)) ())

theorem rank_add {ρ : MatRep F.G Unit k} {Z} (hZ : IsBalanced E F.K S.set Z) (hρ : ρ.IsRep A S.set) (h : ∀ v ∈ Z, localInv ρ.lin v = ⊥)
    {D : Matrix (Fin n) (Fin n) k} {u} (P : Presents (ρ.H1 A S.set Z) D u) : D.rank + finrank k (ρ.SelmerClasses A S.set Z) = n := by
  obtain ⟨m, v, hv⟩ := hZ.isPrimeSet.exists_reps
  have hne := E.nonempty_Pbar.mono hZ.lower
  have := Selmer.finite_cocycles (E.complex.mono hZ.le) hZ.level hρ
  have h1 := Selmer.finrank_classes _ (hρ.range_cobd_le Z)
  have h2 := Selmer.finrank_H1 hZ.stable hne hρ hv (P.equiv k).finiteDimensional
  rw [show ρ.lin.invariants = ⊥ from eq_bot_iff.2 fun x hx => (h _ hne.some_mem).le fun g _ => hx g, finrank_bot,
    finrank_fintype_fun_eq_card] at h1
  rw [Finset.sum_eq_zero fun i _ => by rw [h _ (hv.mem i), finrank_bot]] at h2
  linarith [Selmer.finrank_of_presents P]

variable (S) in
abbrev universalCharacterRep : MatRep F.G Unit S.Λ := .ofChar (C.universalChar ℤ_[p] F.G S.set)

theorem isRep_universalCharacterRep : (universalCharacterRep S).IsRep S.Λ S.set :=
  have : CA.IsCNL ℤ_[p] := {}
  have : CA.IsCNL S.Λ := {}
  (C.selIdeal_eq (W := ℤ_[p]) (A := S.Λ) F.le S.isLevel (.id _) inferInstance fun g => MatRep.ofChar_apply ..).1

theorem localInv_urep_eq_bot [Algebra S.Λ k] {𝔭 : Ideal S.Λ} (e : RingHom.ker (algebraMap S.Λ k) = 𝔭) {w} (h : ¬ S.Collides 𝔭 w) :
    localInv ((universalCharacterRep S).base k).lin w = ⊥ := localInv_eq <| by
  contrapose! h
  intro g hg
  rw [← e, RingHom.sub_mem_ker_iff, map_one]
  simpa using h g hg

theorem finrank_selmer_urep_le_corank [Algebra S.Λ k] {𝔭 : Ideal S.Λ} [𝔭.IsPrime] (e : RingHom.ker (algebraMap S.Λ k) = 𝔭) (h : ∀ w ∈ S, ¬ S.Collides 𝔭 w) :
    finrank k (((universalCharacterRep S).base k).SelmerClasses S.Λ S.set (S.set \ E.P)) ≤ BaseChange₃.corank S 𝔭 ∧
      (S.zeta ∉ 𝔭 → finrank k (((universalCharacterRep S).base k).SelmerClasses S.Λ S.set (S.set \ E.P)) = 0) := by
  have : CA.IsCNL S.Λ := {}
  have hZ := IsBalanced.xi F.le S.isLevel
  have hρ := isRep_universalCharacterRep (S := S)
  refine ⟨?_, fun ne => ?_⟩
  · obtain ⟨n, D, u, -, P, -⟩ := hρ.exists_square hZ
    have key (κ : Type) [Field κ] [Algebra S.Λ κ] (e : RingHom.ker (algebraMap S.Λ κ) = 𝔭) :=
      rank_add hZ (hρ.base κ) (fun w hw => localInv_urep_eq_bot e (h w hw.1)) (P.base_symbol κ)
    let f : 𝔭.ResidueField →+* k := Ideal.ResidueField.lift 𝔭 (algebraMap S.Λ k) e.ge fun a ha => Ne.isUnit fun z => ha (e.le z)
    have le := Charts.rank_map_le_rank_map f.injective (.id _) (D.map (algebraMap S.Λ 𝔭.ResidueField))
    rw [show (D.map (algebraMap S.Λ 𝔭.ResidueField)).map f = D.map (algebraMap S.Λ k) from Matrix.ext fun _ _ =>
      Ideal.ResidueField.lift_algebraMap 𝔭 (algebraMap S.Λ k) e.ge (fun a ha => Ne.isUnit fun z => ha (e.le z)) _] at le
    exact Nat.le_of_add_le_add_left ((Nat.add_le_add_right le _).trans
      ((key k e).trans (key 𝔭.ResidueField 𝔭.ker_algebraMap_residueField).symm).le)
  · rw [(Selmer.selDet_ne_zero_iff F.odd hZ (hρ.base k) fun w hw => localInv_urep_eq_bot e (h w hw.1)).1
      ((hρ.selmerDetGenerator_base k hZ).ne_zero_iff.2 fun z => ne (e.le z)), finrank_bot]

variable (x) in
theorem gchr_mul_gchr_inv (i g) : globalCharacterAt x i g * globalCharacterAt x i g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]

variable [IsCoef p O]

variable (x i l) in
def ratio : S.Λ →+* R := (x.pull (S.glob i / S.glob l)).zp

variable (x i l) in
def ratioRepresentation : MatRep F.G Unit R := (universalCharacterRep S).map (ratio x i l)

theorem ratio_of (g) : ratio x i l (Iwasawa.of ℤ_[p] (S.toCl g)) = globalCharacterAt x i g * globalCharacterAt x l g⁻¹ := by
  rw [ratio, ← Pt.coe_chr, Pt.character_padicIntPoint, Pt.chr_pull, globalCharacterAt_apply, globalCharacterAt_apply, ← Units.val_mul, ← map_mul, map_inv, map_inv, ← div_eq_mul_inv]
  rfl

theorem rrep_apply_eq_gchr_mul (g a b) : ratioRepresentation x i l g a b = globalCharacterAt x i g * globalCharacterAt x l g⁻¹ := by
  rw [← ratio_of]; simp [ratioRepresentation]

theorem isLink_of_mem {𝔰 : Ideal (S.𝔸 O (n + 1))} (h : IsChainPt 𝔰) (lt : i < l) (z : S.zeta ∈ S.ratios 𝔰 i l) :
    S.IsLink (S.ratios 𝔰 i l) ∧ i.1 + 1 = l.1 := by
  obtain ⟨j, -, lk, u⟩ := h.seed.seed l (by omega)
  obtain rfl := u i lt z
  have : l.1 - 1 = i.1 := congrArg Fin.val (u ⟨l.1 - 1, by omega⟩ (show l.1 - 1 < l.1 by omega) (h.chain _ _ (show l.1 - 1 + 1 = l.1 by omega)))
  exact ⟨lk, by omega⟩

theorem not_collides {𝔰 : Ideal (S.𝔸 O (n + 1))} (h : IsChainPt 𝔰) (lt : i < l) (w) (hw : w ∈ S) : ¬ S.Collides (S.ratios 𝔰 i l) w := fun c =>
  have := h.seed.prime
  (isLink_of_mem h lt (BaseChange₃.zeta_mem_of_collides ((BaseChange₃.exists_deep h.large.toFull).imp fun _ a => ⟨a.1, a.2.1.not_mem_pPlaces⟩)
    (by rw [Ideal.mem_comap, map_natCast]; exact h.seed.eis_le Fld.Lev.p_mem_eis) hw c)).1.free w hw c

variable [IsLocalRing R]

theorem p_mem (h : IsChainPt x.centre) : (p : R) ∈ maximalIdeal R := by
  rw [← map_natCast x]; exact h.seed.eis_le Fld.Lev.p_mem_eis

theorem sep (h : IsChainPt x.centre) {w} (hw : w ∈ S) (ne : i ≠ l) : ∃ g : F.G, ↑g ∈ w.D ∧ IsUnit (globalCharacterAt x i g - globalCharacterAt x l g) := by
  wlog lt : i < l generalizing i l
  · exact (this ne.symm (by omega)).imp fun _ a => ⟨a.1, IsUnit.sub_iff.1 a.2⟩
  by_contra! H
  refine not_collides h lt w hw fun g hg => show ratio x i l _ ∈ maximalIdeal R from ?_
  rw [map_sub, map_one, ratio_of, ← gchr_mul_gchr_inv x l g, ← sub_mul]
  exact Ideal.mul_mem_right _ _ (H g hg)

variable [IsArtinianRing R]

theorem isCont_gchr_of_contOver (hp : (p : R) ∈ maximalIdeal R) (hA : x.ContOver A) (i) : IsCont A (globalCharacterAt x i) := by
  obtain ⟨x₀, _, h⟩ := hA
  have u : IsCont (S.𝔸 O (n + 1)) fun g => (Iwasawa.univChar O (S.Tor (n + 1)) g).1 := isCont_char_iff.2 fun m => by
    obtain ⟨U, hU⟩ := Iwasawa.adicCont_univChar (S.Tor (n + 1)) _ (PComplete.mem_maximalIdeal p O) m
    rw [Iwasawa.maximalIdeal_eq]
    exact Filter.mem_of_superset U.mem_nhds_one hU
  exact (isCont_of_sub _ hp x x₀ h _ (letI := x.toAlgebra; u.map (Algebra.linearMap _ R))).comp ((S.glob i).comp S.toCl).continuous

theorem rrep_isRep_and_cocycles_eq (hp : (p : R) ∈ maximalIdeal R) (hA : x.ContOver A) (i l) : (ratioRepresentation x i l).IsRep A S.set ∧
    letI := (ratio x i l).toAlgebra; (ratioRepresentation x i l).cocycles A S.set = (ratioRepresentation x i l).cocycles S.Λ S.set := by
  obtain ⟨x₀, _, h⟩ := hA
  have : CA.IsCNL S.Λ := {}
  have : IsLocalHom (padicIntHom p O) := ((local_hom_TFAE (padicIntHom p O)).out 1 4).2 (by
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
    exact PComplete.mem_maximalIdeal p O)
  let _ := (ratio x i l).toAlgebra
  exact cocycles_of_sub (B := S.Λ) hp x x₀ h (ratio (Pt.univ O (S.Tor (n + 1))) i l)
    ⟨fun a u => .of_map (Iwasawa.mapCoeff S.LevelClassGroup (padicIntHom p O)) a (.of_map (Iwasawa.push O (S.glob i / S.glob l)) _ u)⟩
    (fun _ => rfl) S.isLevel.1 (isRep_universalCharacterRep.base R)

omit [IsArtinianRing R] [CA.IsCNL A] in
theorem split_deep {b} (hb : IsExt (globalCharacterAt x i) (globalCharacterAt x l) b) (h : IsChainPt x.centre) (ne : i ≠ l) {w} (hw : w ∈ S) (d : w.IsDeep F.G) :
    ∃ c, ∀ g : F.G, ↑g ∈ w.D → b g = c * (globalCharacterAt x i g - globalCharacterAt x l g) := by
  obtain ⟨z, hz, u⟩ := sep h hw ne
  obtain ⟨c, hc⟩ := u.dvd (a := b z)
  refine ⟨c, fun g hg => u.mul_left_cancel ?_⟩
  have e := congrArg b (show g * z = z * g from Subtype.ext (d.commute (K := F.K) ⟨hg, g.2⟩ ⟨hz, z.2⟩))
  linear_combination hb g z - hb z g - e + (globalCharacterAt x i g - globalCharacterAt x l g) * hc

variable (S i l) in
def strict : Set (Place p) := if i < l then S.set \ E.P else S.set \ (S.set \ E.P)

theorem mem_selmerCocycles_ratioRepresentation {b} (hb : IsSel A x i l b) (h : IsChainPt x.centre) (hA : x.ContOver A) (ne : i ≠ l) :
    (fun g _ => b g * globalCharacterAt x l g⁻¹) ∈ (ratioRepresentation x i l).selmerCocyclesTrivialOn A S.set (strict S i l) := by
  have co : IsContCocycle A (ratioRepresentation x i l).lin (inertiaOff F.G S.set) fun g _ => b g * globalCharacterAt x l g⁻¹ := by
    refine ⟨fun g g' => funext fun _ => ?_, .pi fun _ => hb.cont.mul ((isCont_gchr_of_contOver (p_mem h) hA l).comp continuous_inv),
      fun g hg => funext fun _ => by simp [hb.unr g hg]⟩
    simp only [lin_eq, rrep_apply_eq_gchr_mul, Pi.add_apply, hb.ext g g', mul_inv_rev, map_mul]
    linear_combination b g * globalCharacterAt x l g⁻¹ * gchr_mul_gchr_inv x l g'
  refine ⟨co, fun w hw => ?_⟩
  have hv : (F.prime w).place ∈ strict S i l := by
    rw [← F.mover_smul]
    have hZ := IsBalanced.xi F.le S.isLevel
    refine (?_ : IsStable F.G (strict S i l)) _ (F.mover_mem w) _ hw
    unfold strict; split_ifs
    exacts [hZ.stable, (S.isLevel.1.diff hZ.stable).stable]
  have mem : (F.prime w).place ∈ S := by unfold strict at hv; split_ifs at hv <;> exact hv.1
  obtain ⟨c, hc⟩ : ∃ c, ∀ g ∈ Dec (F.prime w), b g = c * (globalCharacterAt x i g - globalCharacterAt x l g) := by
    refine (h.deep _ mem).elim (fun wild => hb.split _ wild ?_) (split_deep hb.ext h ne mem)
    unfold strict at hv; split_ifs at hv with lt
    · simpa [Out, up, hv.2] using lt
    · simpa [Out, up, not_not.1 fun a => hv.2 ⟨mem, a⟩] using (show l < i by omega)
  have e : (⟨_, F.mover_mem w⟩ : F.G)⁻¹ • (F.prime w).place = w := inv_smul_eq_iff.2 (F.mover_smul w).symm
  refine ⟨_, fun d hd => co.trivial_smul (z := (F.prime w).place) (x := fun _ => c) (fun g hg => funext fun _ => ?_)
    (⟨_, F.mover_mem w⟩ : F.G)⁻¹ d (by rw [e, hd])⟩
  simp only [lin_eq, rrep_apply_eq_gchr_mul, Pi.sub_apply, hc g hg]
  linear_combination -c * gchr_mul_gchr_inv x l g

variable {x : Pt O (S.Tor (n + 1)) k} (h : IsChainPt x.centre) (hA : x.ContOver A)
include h hA

theorem finrank_symm (lt : i < l) : finrank k ((ratioRepresentation x i l).SelmerClasses A S.set (strict S i l)) = finrank k ((ratioRepresentation x l i).SelmerClasses A S.set (strict S l i)) := by
  have e : (ratioRepresentation x i l).tate A = ratioRepresentation x l i := by
    rw [MatRep.tate_eq_dual (by simpa using p_mem h) F.mu]
    ext; simp [rrep_apply_eq_gchr_mul, mul_comm]
  have reg {i l} (ne : i ≠ l) {w} (hw : w ∈ S) : localInv (ratioRepresentation x i l).lin w = ⊥ := localInv_eq <| (sep h hw ne).imp fun g a =>
    ⟨a.1, fun z => a.2.ne_zero (by rw [rrep_apply_eq_gchr_mul] at z; linear_combination globalCharacterAt x l g * z - globalCharacterAt x i g * gchr_mul_gchr_inv x l g)⟩
  have := Selmer.finrank_Sel_regular F.odd (.xi F.le S.isLevel) (rrep_isRep_and_cocycles_eq (p_mem h) hA i l).1 (Q := ∅) (w := Empty.elim)
    ⟨nofun, nofun, nofun⟩ (Set.empty_subset _) (fun w hw => reg lt.ne hw.1) fun w hw => by rw [e]; exact reg lt.ne' hw.1.1
  rw [e, Fintype.sum_empty, add_zero] at this
  rwa [show strict S i l = _ from if_pos lt, show strict S l i = _ from if_neg lt.not_gt]

theorem finrank_selmer_ratioRepresentation_le_one (ne : i ≠ l) : finrank k ((ratioRepresentation x i l).SelmerClasses A S.set (strict S i l)) ≤ 1 ∧
    (¬ Adj i l → finrank k ((ratioRepresentation x i l).SelmerClasses A S.set (strict S i l)) = 0) := by
  wlog lt : i < l generalizing i l
  · rw [← finrank_symm h hA (show l < i by omega)]
    exact (this ne.symm (by omega)).imp_right fun a b => a fun c => b c.symm
  let _ := (ratio x i l).toAlgebra
  have e : (ratioRepresentation x i l).SelmerClasses A S.set (strict S i l) = (ratioRepresentation x i l).SelmerClasses S.Λ S.set (S.set \ E.P) := by
    rw [MatRep.SelmerClasses, MatRep.selmerCocyclesTrivialOn, (rrep_isRep_and_cocycles_eq (p_mem h) hA i l).2, strict, if_pos lt]
  obtain ⟨a, b⟩ := finrank_selmer_urep_le_corank (k := k) (𝔭 := S.ratios x.centre i l)
    (congrArg (Ideal.comap (ratio x i l)) maximalIdeal_eq_bot.symm) (not_collides h lt)
  rw [e]
  by_cases z : S.zeta ∈ S.ratios x.centre i l
  · obtain ⟨lk, adj⟩ := isLink_of_mem h lt z
    exact ⟨a.trans (BaseChange₃.isSimple_of_isLink lk).corank_le, fun c => (c (.inl adj)).elim⟩
  · exact ⟨(b z).trans_le zero_le_one, fun _ => b z⟩

theorem line (ne : i ≠ l) : ∃ b₀ : F.G → k, ∀ b, IsSel A x i l b →
    ∃ a c, (¬ Adj i l → a = 0) ∧ ∀ g, b g = a * b₀ g + c * (globalCharacterAt x i g - globalCharacterAt x l g) := by
  have := Selmer.finite_cocycles (E.complex.mono F.le) S.isLevel (rrep_isRep_and_cocycles_eq (p_mem h) hA i l).1
  have : FiniteDimensional k ((ratioRepresentation x i l).SelmerClasses A S.set (strict S i l)) := Module.Finite.map _ _
  obtain ⟨le, far⟩ := finrank_selmer_ratioRepresentation_le_one h hA ne
  obtain ⟨v, hv⟩ := finrank_le_one_iff.1 le
  have key (w) : ∃ a : k, (¬ Adj i l → a = 0) ∧ a • v = w := by
    by_cases c : Adj i l
    · exact (hv w).imp fun _ e => ⟨(absurd c ·), e⟩
    · exact ⟨0, fun _ => rfl, (finrank_zero_iff.1 (far c)).elim _ _⟩
  obtain ⟨_, β, hβ, rfl⟩ := v
  refine ⟨fun g => β g () * globalCharacterAt x l g, fun b hb => ?_⟩
  obtain ⟨a, a0, e⟩ := key ⟨_, _, mem_selmerCocycles_ratioRepresentation hb h hA ne, rfl⟩
  obtain ⟨c, hc⟩ := (Submodule.Quotient.eq _ (y := a • β)).1 (congrArg Subtype.val e).symm
  refine ⟨a, c (), a0, fun g => ?_⟩
  have e := congrFun₂ hc g ()
  simp only [cobd_apply, lin_eq, rrep_apply_eq_gchr_mul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e
  linear_combination -globalCharacterAt x l g * e + (globalCharacterAt x i g * c () - b g) * gchr_mul_gchr_inv x l g

end ArtinAllFields.EisensteinLadder.FlagFilling.ScalarSelmerTopology
