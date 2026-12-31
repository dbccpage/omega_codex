import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.SolubleDescent
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharactersOnTheLine
section
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain WithZero ClassFieldsTheory.LT Filter Topology NumberField ClassFieldsTheory.LA
noncomputable section
namespace LocalGlobalTorsion.T.CyclotomicInertia
variable {l : ℕ} [Fact l.Prime] {x : Pt} {j : Qb →+* Ql l} {e : x.K →+* Ql l}
lemma hecke_pos {k : Fld} [NumberField k] (hc : CFT) {A : Type} [CommGroup A] [TopologicalSpace A]
    [T2Space A] {χ : Gal k →* A} (hχ : Continuous χ) (a) (ha : ∀ v, 0 < ((a.1 v : ℝˣ) : ℝ)) :
    hecke k χ (a, 1) = 1 := by
  obtain ⟨h1, h2⟩ := hecke_inf hc.gr k hχ
  obtain ⟨y, z⟩ := a
  let i : ({w : InfinitePlace k // w.IsReal} → ℝˣ) →* IdeleGroup₄ k := (MonoidHom.inl _ _).comp (MonoidHom.inl _ _)
  have e : (((y, z), 1) : IdeleGroup₄ k) = i y * ((1, z), 1) := by simp [i]
  rw [e, map_mul, h2, mul_one, ← Finset.univ_prod_mulSingle y, map_prod, map_prod]
  exact Finset.prod_eq_one fun v _ => (h1 v _).1 (by simpa using ha v)
lemma val_l (hl : (l : Zb) ∈ x.P) : Valued.v ((l : ℕ) : x.K) ≤ WithZero.exp (-1 : ℤ) := by
  have h1 : (l : 𝓞 x.k) ∈ x.v.asIdeal := (R.mem_over x.ov).1 hl
  have h2 := (x.v.intValuation_le_pow_iff_mem (l : 𝓞 x.k) 1).2 (by simpa using h1)
  have h3 : ((l : ℕ) : x.K) = algebraMap x.k x.K (algebraMap (𝓞 x.k) x.k (l : 𝓞 x.k)) := by simp
  have h4 : Valued.v (algebraMap x.k x.K (algebraMap (𝓞 x.k) x.k (l : 𝓞 x.k))) = x.v.intValuation (l : 𝓞 x.k) :=
    (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' x.v _).trans (HeightOneSpectrum.valuation_of_algebraMap _ _)
  rw [h3, h4]
  simpa using h2
theorem cyclotomicChar_eq_localReciprocity_on_inertia (hc : CFT) (h : ClassFieldsTheory.T.Emb x j e) (hk : x.k = ⊥) (hl : (l : Zb) ∈ x.P) {γ} {w : x.W}
    (h1 : (w : G) = PadicHodge.res j γ) (h2 : (w : G) ∈ LocalInertiaGroup x.k x.P) : ep γ = e (weilReciprocityMap x w) := by
  obtain ⟨μ, m1, m2⟩ := ex_mu hc h Ch_holds_ep
  have rat : ∀ a : x.k, ∃ r : ℚ, (r : x.k) = a := fun ⟨a, ha⟩ => by
    obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 (hk ▸ ha)
    exact ⟨r, Subtype.ext (by simp)⟩
  have rk : Module.finrank ℚ x.k = 1 := by rw [hk]; exact IntermediateField.finrank_bot
  let χ : Gal x.k →* (Ql l)ˣ := MonoidHom.toHomUnits ⟨⟨fun g => eps l g, GaloisComparison.eps_one l⟩, fun a b => R.eps_mul' _ _⟩
  have cχ : Continuous χ := R.cont_units (eps_cont.comp continuous_subtype_val)
  obtain ⟨c1, c2, -⟩ := (hecke' hc weil).spec x.k _ χ cχ
  have loc : ∀ v P hP ho (w : WW x.k P), (hecke x.k χ (R.atF v (weilReciprocityMap ⟨x.k, x.fd, v, P, hP, ho⟩ w)) : Ql l) = eps l w :=
    fun v P hP ho w => by
      have := hP
      rw [R.loc_rec hc cχ, R.ext1_mem _ (weilGroup_le_loc w.2).2]; rfl
  have l1 : ∀ b, (hecke x.k χ (R.atF x.v b) : Ql l) = μ b := fun b => by
    obtain ⟨w, rfl⟩ := rec_surj hc x b
    obtain ⟨γ, hγ⟩ := LarsenPink.res_surj x.max h.1 ((weil.le x).2 w.2).1
    rw [m1 γ w hγ.symm, loc x.v x.P x.max x.ov w, ← hγ, (PadicHodge.trans l).eps]
  have l2 : ∀ v, v ≠ x.v → ∀ b, (hecke x.k χ (R.atF v b) : Ql l) = (Ideal.absNorm v.asIdeal : Ql l) ^ (-od b) :=
    fun v hv b => by
      obtain ⟨P, hP, ho⟩ := exists_over x.k v
      obtain ⟨w, rfl⟩ := rec_surj hc ⟨x.k, x.fd, v, P, hP, ho⟩ b
      rw [loc, ord_weilReciprocityMap hc ⟨x.k, x.fd, v, P, hP, ho⟩, neg_neg, ← (weil.phi ⟨x.k, x.fd, v, P, hP, ho⟩).2.2.2]
      refine eps_W (fun hl => hv (HeightOneSpectrum.ext (Ideal.ext fun a => ?_))) w.2
      obtain ⟨j', hj⟩ := (PadicHodge.trans l).ex P hP hl
      obtain ⟨r, hr⟩ := rat a
      rw [← ho, ← x.ov]
      refine (hj _).trans (Iff.trans ?_ (h.1 _).symm)
      change ‖j' ((a : x.k) : Qb)‖ < 1 ↔ ‖j ((a : x.k) : Qb)‖ < 1
      simp [← hr]
  have key : ∀ (u : x.kˣ) (r : ℚ), (r : x.k) = u → 0 < r → od (evI x.v (principalIdele₄ _ u)) = 0 →
      μ (evI x.v (principalIdele₄ _ u)) = e (evI x.v (principalIdele₄ _ u)) := fun u r hr r0' hu => by
    obtain ⟨S, hS⟩ := R.exists_finset_ideleComponent_mem_units₂ (principalIdele₄ _ u)
    have hS' : ∀ v ∉ S.erase x.v, od (evI v (principalIdele₄ _ u)) = 0 := fun v hv => by
      by_cases h : v = x.v
      exacts [h ▸ hu, hS v fun a => hv (Finset.mem_erase.2 ⟨h, a⟩)]
    have hp : ∀ v, 0 < (((principalIdele₄ x.k u).1.1 v : ℝˣ) : ℝ) := fun v => by
      have : (((principalIdele₄ x.k u).1.1 v : ℝˣ) : ℝ) = InfinitePlace.embedding_of_isReal v.2 (u : x.k) := rfl
      rw [this, ← hr, map_ratCast]; exact_mod_cast r0'
    have := R.prod_formula (μ := hecke x.k χ) c1 (insert x.v (S.erase x.v)) (a := principalIdele₄ _ u)
      (hecke_pos hc cχ _ hp) fun v hv => Units.ext (by
        rw [Finset.mem_insert, not_or] at hv
        simp [l2 v hv.1, hS' v hv.2])
    have := congrArg Units.val this
    rw [Finset.prod_insert (Finset.notMem_erase _ _)] at this
    simp only [c2, Units.val_one, Units.val_mul, l1, Units.coe_prod] at this
    rw [Finset.prod_congr rfl fun v hv => l2 v (Finset.ne_of_mem_erase hv) _] at this
    have pf := congrArg (fun z : ℚ => (z : Ql l)) (prod_f u _ hS')
    have r0 : (r : Ql l) ≠ 0 := by exact_mod_cast r0'.ne'
    have n : Algebra.norm ℚ (u : x.k) = r := by
      rw [← hr, show (r : x.k) = algebraMap ℚ _ r from rfl, Algebra.norm_algebraMap, rk, pow_one]
    rw [n, abs_of_pos r0'] at pf
    push_cast at pf
    rw [pf, eq_mul_inv_iff_mul_eq₀ r0, one_mul] at this
    rw [← this]
    change _ = e (algebraMap x.k x.K u)
    rw [← hr]; simp
  have cZ : IsClosed {b : x.Kˣ | μ b = e b} :=
    isClosed_eq (cont_mu h.2.1 m2) (h.2.1.comp Units.continuous_val)
  have hneg : μ (-1 : x.Kˣ) = e ((-1 : x.Kˣ) : x.K) := by
    have lp : ∀ n : ℕ, (0 : ℚ) < (l : ℚ) ^ (n + 1) - 1 := fun n => by
      have h2 : (2 : ℚ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).two_le
      have : (1 : ℚ) < (l : ℚ) ^ (n + 1) := one_lt_pow₀ (by linarith) (by omega)
      linarith
    have aq : ∀ n : ℕ, ((((l : ℚ) ^ (n + 1) - 1 : ℚ)) : x.k) = (l : x.k) ^ (n + 1) - 1 := fun n => by push_cast; rfl
    let a : ℕ → x.kˣ := fun n => Units.mk0 ((l : x.k) ^ (n + 1) - 1) (by
      rw [← aq]; exact_mod_cast (lp n).ne')
    have ev : ∀ n, ((evI x.v (principalIdele₄ _ (a n)) : x.Kˣ) : x.K) = ((l : ℕ) : x.K) ^ (n + 1) - 1 := fun n => by
      change algebraMap x.k x.K ((l : x.k) ^ (n + 1) - 1) = _
      simp
    have tl : Tendsto (fun n : ℕ => ((l : ℕ) : x.K) ^ n) atTop (𝓝 0) :=
      Valued.tendsto_zero_pow_of_v_lt_one ((val_l hl).trans_lt (by
        rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega))
    have T : Tendsto (fun n => (evI x.v (principalIdele₄ _ (a n)) : x.Kˣ)) atTop (𝓝 (-1)) := by
      refine Units.isEmbedding_val₀.tendsto_nhds_iff.2 ?_
      have := (tl.comp (tendsto_add_atTop_nat 1)).sub_const 1
      simp only [zero_sub] at this
      refine (this.congr fun n => (ev n).symm).trans (le_of_eq ?_)
      simp
    have m1' : (-1 : x.Kˣ) ∈ CompletionUnits x.v := mem_completionUnits_iff_valued.2 (by simp)
    have ev' := T.eventually ((isOpen_completionUnits x.v).mem_nhds m1')
    exact cZ.mem_of_tendsto T (ev'.mono fun n hn => key (a n) _ (aq n) (lp n) hn)
  have all : ∀ u : x.kˣ, od (evI x.v (principalIdele₄ _ u)) = 0 →
      μ (evI x.v (principalIdele₄ _ u)) = e (evI x.v (principalIdele₄ _ u)) := fun u hu => by
    obtain ⟨r, hr⟩ := rat u
    have rn : r ≠ 0 := by
      rintro rfl; exact u.ne_zero (by simpa using hr.symm)
    rcases rn.lt_or_gt with r0 | r0
    · have en : (evI x.v (principalIdele₄ _ (-u)) : x.Kˣ) = -evI x.v (principalIdele₄ _ u) := Units.ext (by
        change algebraMap x.k x.K ((-u : x.kˣ) : x.k) = -algebraMap x.k x.K (u : x.k)
        rw [Units.val_neg, map_neg])
      have o : od (evI x.v (principalIdele₄ _ (-u))) = 0 := by
        have : evI x.v (principalIdele₄ _ u) ∈ CompletionUnits x.v := hu
        rw [en]
        exact mem_completionUnits_iff_valued.2 (by simpa using mem_completionUnits_iff_valued.1 this)
      have k1 := key (-u) (-r) (by simp [hr]) (by linarith) o
      have e1 : (evI x.v (principalIdele₄ _ u) : x.Kˣ) = -1 * evI x.v (principalIdele₄ _ (-u)) := by rw [en]; simp
      rw [e1, map_mul, Units.val_mul, map_mul, k1, hneg]
    · exact key u r hr r0 hu
  rw [← m1 γ w h1]
  have d : Dense (Set.range fun u : x.kˣ => evI x.v (principalIdele₄ _ u)) :=
    ((HeightOneSpectrum.denseRange_algebraMap x.k x.v).preimage Units.isOpenMap_val).mono fun b hb => by
      obtain ⟨a, ha⟩ := Set.mem_range.1 (Set.mem_preimage.1 hb)
      exact ⟨Units.mk0 a (by rintro rfl; exact b.ne_zero (ha.symm.trans (map_zero _))), Units.ext ha⟩
  exact closure_minimal (t := {b : x.Kˣ | μ b = e b}) (by rintro _ ⟨a, u, rfl⟩; exact all u a) cZ
    (d.open_subset_closure_inter (isOpen_completionUnits x.v) (show od _ = 0 by
      rw [ord_weilReciprocityMap hc, ((weil.ker x w w.2).1).2 h2, neg_zero]))
end LocalGlobalTorsion.T.CyclotomicInertia
end
end
section
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain WithZero ClassFieldsTheory.LT Filter Topology NumberField ClassFieldsTheory.LA
noncomputable section
namespace LocalGlobalTorsion.T.CyclotomicInertia
variable {l : ℕ} [Fact l.Prime]
theorem eps_loc (x : WeilDeligneTheory.Pt) (hs : Dec x.P ≤ Gal x.k) {j : Qb →+* Ql l} {e : x.K →+* Ql l} (h : ClassFieldsTheory.T.Emb x j e)
    (hl : (l : Zb) ∈ x.P) (w : x.W) (hw : (w : G) ∈ LocalInertiaGroup x.k x.P) : eps l w = e (weilReciprocityMap x w) := by
  let x0 : WeilDeligneTheory.Pt := ptP ⊥ inferInstance x.P x.max
  have hle : x0.IsLocalExtension x := ⟨bot_le, rfl⟩
  obtain ⟨f, hf, -⟩ := WeilDeligneTheory.F.ext x0 x hle
  have h1 := locDeg hle hf
  have hD : x0.D ≤ x.D := fun g hg => ⟨hg.1, hs hg.1⟩
  rw [Subgroup.relIndex_eq_one.2 (show x0.D ≤ x.D from hD)] at h1
  let _ := f.toAlgebra
  have hW := (weil.sub x0 x hle).1
  have mW : (w : G) ∈ x0.W := (hW.le w.2).1
  let w0 : x0.W := ⟨w, mW⟩
  have h0 : ClassFieldsTheory.T.Emb x0 j (e.comp f) := ⟨h.1, h.2.1.comp hf.1, fun a => by
    have hb : (a : Qb) ∈ x.k := (bot_le : (⊥ : Fld) ≤ x.k) a.2
    rw [RingHom.comp_apply, hf.2 a ⟨_, hb⟩ rfl, h.2.2]⟩
  obtain ⟨γ, hγ⟩ := LarsenPink.res_surj x.max h.1 (weilGroup_le_loc w.2).1
  have e1 := cyclotomicChar_eq_localReciprocity_on_inertia ClassFieldsTheory.classFieldTheory_of_reciprocity h0 rfl hl (w := w0) hγ.symm ⟨hw.1, (weilGroup_le_loc mW).2⟩
  have e2 := rec_norm ClassFieldsTheory.classFieldTheory_of_reciprocity x0 x hle w0 w rfl
  rw [localNorm_eq₂ hle.1 ((isExt_iff hle.1).1 hf)] at e2
  obtain ⟨c, hc⟩ : ∃ c, algebraMap x0.K x.K c = (weilReciprocityMap x w : x.K) := by
    have : (weilReciprocityMap x w : x.K) ∈ (⊥ : Subalgebra x0.K x.K) := by
      rw [Subalgebra.bot_eq_top_of_finrank_eq_one h1]; trivial
    exact Algebra.mem_bot.1 this
  rw [← hc, Algebra.norm_algebraMap, h1, pow_one] at e2
  rw [← hc, show e (algebraMap x0.K x.K c) = (e.comp f) c from rfl, ← e2, ← e1, ← hγ]
  exact (PadicHodge.trans l).eps j γ
end LocalGlobalTorsion.T.CyclotomicInertia
namespace LocalGlobalTorsion.T
theorem cyc_holds₂ : Cyc := by
  intro l _ F _ w P g n M hO hl hD hg hn
  let x : WeilDeligneTheory.Pt := WeilDeligneTheory.Pt.mk F inferInstance w P hO.1 hO.2
  have hW : g ∈ x.W := (weil.le x).1 hg
  obtain ⟨j, hj⟩ := (PadicHodge.trans l).ex P hO.1 hl
  obtain ⟨e, he⟩ := EllipticTateModule.InertiaCyclotomicReciprocity.ex_emb x hj
  have e1 := CyclotomicInertia.eps_loc x hD he hl ⟨g, hW⟩ hg
  have rc_eq : TameTaylorWilesSystems.rc w P g = ((weilReciprocityMap x ⟨g, hW⟩ : x.Kˣ) : x.K) := by
    simp only [TameTaylorWilesSystems.rc, hO, WeilDeligneTheory.subgroupExtendByZero₃, dite_true]; exact dif_pos hW
  have l0 : ((l : ℕ) : x.K) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have n0 : ‖(l : Ql l)‖ ≠ 0 := norm_ne_zero_iff.2 (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  let y : x.K := ((weilReciprocityMap x ⟨g, hW⟩ : x.Kˣ) : x.K) - (n : x.K)
  have ey : e y = eps l g - n := by
    simp only [y, map_sub, map_natCast]
    rw [← e1]
  have h1 : ‖e (y / (l : x.K) ^ M)‖ ≤ 1 := by
    rw [map_div₀, map_pow, map_natCast, norm_div, norm_pow, ey]
    exact div_le_one_of_le₀ hn (by positivity)
  have h2 := le_of he.2.1 h1
  have h3 : y = y / (l : x.K) ^ M * (l : x.K) ^ M := by field_simp
  rw [rc_eq]
  change Valued.v y ≤ _
  rw [h3, map_mul, map_pow]
  calc _ ≤ 1 * (WithZero.exp (-1 : ℤ)) ^ M := mul_le_mul' h2 (pow_le_pow_left' (CyclotomicInertia.val_l hl) M)
    _ = _ := by rw [one_mul, ← WithZero.exp_nsmul]; simp
end LocalGlobalTorsion.T
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.IwahoriInertiaTraces
def IwahoriInertiaEigenvaluesRootsOfUnity : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (F : Fld) [NumberField F] [IsCMField F] (Pi : Cusp F (Fin 4))
  (r : Rep 4 (Ol l)) (w : Pl F) (P : Ideal Zb) (χ : Fin 4 → Fv w → Ql l), 8 < l → UnitaryTraceFormula.IsLargeCMField F 5 → AutomorphicTensorProduct.IsUnramifiedCMField F → (∀ v ∈ UnitaryTraceFormula.ovP F l, cP (E := F) v ≠ v) →
  UnitaryTraceFormula.Coh 0 Pi → UnitaryTraceFormula.SphIn Pi → (∃ S : Finset (Pl F), ∀ v ∉ S, (Pi.loc v).Sph) → IsAttachedGaloisRep ι Pi r → TameTaylorWilesSystems.Ov w P → (l : Zb) ∉ P →
  cP (E := F) w ≠ w → qw w ≡ 1 [MOD l] → (∀ i, TameTaylorWilesSystems.IsTameChar w (χ i)) → (∀ i z, ‖χ i z‖ ≤ 1) →
  (∀ i j, i.val < 2 → 2 ≤ j.val → ∃ z, Valued.v z = 1 ∧ ‖χ i z - χ j z‖ = 1) →
  TameTaylorWilesSystems.Iso (Pi.loc w).π (TameTaylorWilesSystems.IwahoriSubgroup₃ w 4) (TameTaylorWilesSystems.chB w (fun i => i.val) fun i z => ι (χ i z)) ≠ ⊥ →
  ∀ g ∈ Ine P ⊓ Gal F, ∃ N, 0 < N ∧ (∀ x ∈ (gen r g).val.charpoly.roots, x ^ N = 1) ∧ ∀ i, χ i (TameTaylorWilesSystems.rc w P g) ^ N = 1
def IwahoriInertiaTraceCongruence : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (F : Fld) [NumberField F] [IsCMField F] (Pi : Cusp F (Fin 4))
  (r : Rep 4 (Ol l)) (w : Pl F) (P : Ideal Zb) (χ : Fin 4 → Fv w → Ql l), 8 < l → UnitaryTraceFormula.IsLargeCMField F 5 → AutomorphicTensorProduct.IsUnramifiedCMField F → (∀ v ∈ UnitaryTraceFormula.ovP F l, cP (E := F) v ≠ v) →
  UnitaryTraceFormula.Coh 0 Pi → UnitaryTraceFormula.SphIn Pi → (∃ S : Finset (Pl F), ∀ v ∉ S, (Pi.loc v).Sph) → IsAttachedGaloisRep ι Pi r → TameTaylorWilesSystems.Ov w P → (l : Zb) ∉ P →
  cP (E := F) w ≠ w → qw w ≡ 1 [MOD l] → (∀ i, TameTaylorWilesSystems.IsTameChar w (χ i)) → (∀ i z, ‖χ i z‖ ≤ 1) →
  (∀ i j, i.val < 2 → 2 ≤ j.val → ∃ z, Valued.v z = 1 ∧ ‖χ i z - χ j z‖ = 1) →
  TameTaylorWilesSystems.Iso (Pi.loc w).π (TameTaylorWilesSystems.IwahoriSubgroup₃ w 4) (TameTaylorWilesSystems.chB w (fun i => i.val) fun i z => ι (χ i z)) ≠ ⊥ →
  ∀ g ∈ Ine P ⊓ Gal F, ∀ n : ℕ, ∃ x : Ol l, ((gen r g).val ^ n).trace - ∑ i, χ i (TameTaylorWilesSystems.rc w P g) ^ n = (l : Ql l) * x

variable {l : ℕ} [Fact l.Prime]

theorem ex_fn {α : Type} (s : Multiset α) {n : ℕ} (h : s.card = n) : ∃ f : Fin n → α, Finset.univ.val.map f = s := by
  induction s using Quot.ind with
  | _ L =>
    obtain rfl : L.length = n := h
    exact ⟨L.get, by rw [Fin.univ_val_map, List.ofFn_get]; rfl⟩

theorem card_roots (M : Matrix (Fin 4) (Fin 4) (Ql l)) : M.charpoly.roots.card = 4 := by
  rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem tr_pow (ι : Ql l ≃+* ℂ) (M : Matrix (Fin 4) (Fin 4) (Ql l)) (n : ℕ) :
    (M ^ n).trace = (M.charpoly.roots.map (· ^ n)).sum := by
  apply ι.injective
  have e1 : ι (M ^ n).trace = ((M.map ι) ^ n).trace := by
    rw [show (M.map ι) = ι.toRingHom.mapMatrix M from rfl, ← map_pow]
    simp [Matrix.trace, map_sum]
  have e2 : (M.map ι).charpoly.roots = M.charpoly.roots.map ι := by
    rw [show (M.map ι).charpoly = (M.map ι.toRingHom).charpoly from rfl, Matrix.charpoly_map]
    exact (roots_map_of_injective_of_card_eq_natDegree ι.injective
      (IsAlgClosed.card_roots_eq_natDegree)).symm
  rw [e1, AutomorphicRepresentationsGL.tr_pow, e2, map_multiset_sum, Multiset.map_map, Multiset.map_map]
  simp

theorem charpoly_eq_prod_of_trace_pow_congr (hR : RtU) (ι : Ql l ≃+* ℂ) (hl : 8 < l) (M : Matrix (Fin 4) (Fin 4) (Ql l)) (c : Fin 4 → Ql l)
    {N : ℕ} (hN : 0 < N) (hz : ∀ x ∈ M.charpoly.roots, x ^ N = 1) (hc : ∀ i, c i ^ N = 1)
    (hg : ∀ n : ℕ, ∃ x : Ol l, (M ^ n).trace - ∑ i, c i ^ n = (l : Ql l) * x) :
    M.charpoly = ∏ i, (X - C (c i)) := by
  obtain ⟨f, hf⟩ := ex_fn _ (card_roots M)
  have fm : ∀ i, f i ∈ M.charpoly.roots := fun i => hf ▸ Multiset.mem_map_of_mem f (Finset.mem_univ_val i)
  let z : Fin 4 → Ol l := fun i => ⟨f i, DworkFamily.M.MonodromyTraceIdentity.mem_integers_of_pow_eq_one₂ hN (hz _ (fm i))⟩
  let c' : Fin 4 → Ol l := fun i => ⟨c i, DworkFamily.M.MonodromyTraceIdentity.mem_integers_of_pow_eq_one₂ hN (hc i)⟩
  have tf : ∀ n : ℕ, (M ^ n).trace = ∑ i, f i ^ n := fun n => by
    rw [tr_pow ι, ← hf, Multiset.map_map]; rfl
  have key := hR l z c' hl ⟨N, hN, fun i => ⟨Subtype.ext (by simp [z, hz _ (fm i)]),
    Subtype.ext (by simp [c', hc i])⟩⟩ (fun n => by
      obtain ⟨x, hx⟩ := hg n
      refine ⟨x, Subtype.ext ?_⟩
      rw [tf] at hx
      simpa [z, c'] using hx)
  have e : Finset.univ.val.map f = Finset.univ.val.map c := by
    have := congrArg (Multiset.map (fun x : Ol l => (x : Ql l))) key
    simpa [Multiset.map_map, Function.comp_def, z, c'] using this
  rw [← Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (Matrix.charpoly_monic M)
    IsAlgClosed.card_roots_eq_natDegree, ← hf, e, Multiset.map_map]
  rfl
end LocalGlobalTorsion.T.IwahoriInertiaTraces
end
end
section
open CharactersWithLocalConditions LocalLiftingRing Polynomial
open AutomorphyLiftingStatement hiding Pl

namespace LocalGlobalTorsion.T
theorem galoisInertiaSeparatedBlocks_of (hrt : RtU) (hA : IwahoriInertiaTraces.IwahoriInertiaEigenvaluesRootsOfUnity) (hB : IwahoriInertiaTraces.IwahoriInertiaTraceCongruence) : GaloisInertiaSeparatedBlocks := by
  intro l _ ι F _ _ Pi r w P χ hl a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 g hg
  obtain ⟨N, hN, hz, hc⟩ := hA l ι F Pi r w P χ hl a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 g hg
  exact IwahoriInertiaTraces.charpoly_eq_prod_of_trace_pow_congr hrt ι hl _ _ hN hz hc (hB l ι F Pi r w P χ hl a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 g hg)
end LocalGlobalTorsion.T
end
