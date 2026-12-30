import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionNine.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionOne.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part01.Lemmas.Part29
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part01.Lemmas.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part01.Lemmas.Part31

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas.L
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels IntermediateField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.AbsoluteGenusZero.N.Pf Filter Topology
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis Cor)
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S (IsLatticePreservingMatrix IsCutOutOfCurves₂ exists_embedding_relations_mod_range exists_sum_comp_proj_eq_sum det_pi_comp_proj)
theorem l8_up {l : ℕ} [Fact l.Prime] {I : Type} [Fintype I] (k : I → FinitePadicSubfield l) : ∃ k' : FinitePadicSubfield l, ∀ i, (k i).1 ≤ k'.1 :=
  (exists_common_extension_field ⟨⊥, inferInstance⟩ (k ∘ (Fintype.equivFin I).symm)).imp fun _ o i => by simpa using o.2 (Fintype.equivFin I i)
theorem sectionNine_lemma9 {l : ℕ} [Fact l.Prime] {k k' : FinitePadicSubfield l} (h : k.1 ≤ k'.1) {σ} (o : IsIsometryFixingField k' σ) : IsIsometryFixingField k σ := ⟨o.1, fun c n => o.2 c (h n)⟩
theorem sectionNine_lemma2 {l : ℕ} [Fact l.Prime] {Ω F W E : Type} [Field Ω] [Field F] [Algebra Ω F] [AddCommGroup W] [Module ℚ_[l] W] [AddCommGroup E] [Module ℚ_[l] E] {T : PicardTorsionBasis l Ω F} {U : Submodule ℚ_[l] (Fin T.w → ℚ_[l])} {L : Submodule (RationalSubfieldOfPadics l) (U →ₗ[ℚ_[l]] E)} {r : ℕ}
    {ι : W →ₗ[ℚ_[l]] Fin r → U} {u t} {s : ConstantPreservingAut₃ Ω F} (h : ∃ f : End ℚ_[l] U, (∀ v, (f v).1 = ms T s v) ∧ ∀ j ∈ L, t ∘ₗ j ∘ₗ f ∈ L) {A : Fin r → Fin r → End ℚ_[l] (Fin T.w → ℚ_[l])} (a : ∀ i j, ∃ a, ∃ N ≠ (0 : ℤ), IsCorrespondenceStable L a ∧ mq T a = N • A i j)
    (b : ∀ v i, (ι (u v) i).1 = ∑ j, ms T s (A i j (ι v j))) (c : ∀ y j, ∃ v, ∀ i, (ι v i).1 = ms T s (A i j y)) : IsLatticePreservingMatrix L ι u t := by
  obtain ⟨f, e1, e2⟩ := h
  have mi : Injective (ms T s) := (injective_iff_map_eq_zero _).2 (eq_zero_of_matrix_push_eq_zero T _)
  have fs : Surjective f := LinearMap.injective_iff_surjective.1 fun y y' o => Subtype.ext (mi (by rw [← e1, ← e1, o]))
  have au (i j y) : A i j y ∈ U := (c y j).elim fun z o => (fs (ι z i)).elim fun z' u => mi ((e1 z').symm.trans ((congrArg _ u).trans (o i))) ▸ z'.2
  refine ⟨fun i j => f ∘ₗ (A i j).restrict fun y _ => au i j y, fun i j y u => ?_, fun v i => Subtype.ext ((b v i).trans ?_), fun y j => (c y j).imp fun v o => funext fun i => Subtype.ext ((o i).trans (e1 ⟨_, au i j _⟩).symm)⟩
  · obtain ⟨x, N, n, p, q⟩ := a i j
    have := L.smul_mem (N : RationalSubfieldOfPadics l)⁻¹ (p (N • (A i j).restrict fun y _ => au i j y) (fun v => by rw [q]; rfl) _ (e2 y u))
    rwa [LinearMap.comp_smul, ← Int.cast_smul_eq_zsmul (RationalSubfieldOfPadics l), inv_smul_smul₀ (Int.cast_ne_zero.2 n)] at this
  rw [AddSubmonoidClass.coe_finsetSum]
  exact Finset.sum_congr rfl fun j _ => (e1 ⟨_, au i j _⟩).symm
section
variable {p : ℕ} [Fact p.Prime] {M E U Z A : Type} [AddCommGroup M] [Module ℚ_[p] M] [AddCommGroup E] [Module ℚ_[p] E] [AddCommGroup U] [Module ℚ_[p] U] [AddCommGroup Z] [Module ℚ_[p] Z] {V : A → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℚ_[p] (V x)] {r j : ℕ}
theorem l8_P (B : ∀ x, M →ₗ[ℚ_[p]] V x) (i : ∀ v, (∀ x, B x v = 0) → v = 0) (s : ∀ y : ∀ x, V x, ∃ v, ∀ x, B x v = y x) (ρ : ∀ x, Au p → End ℚ_[p] (V x)) : ∃ u : Au p → End ℚ_[p] M, (∀ σ x v, B x (u σ v) = ρ x σ (B x v)) ∧
    ∀ j, ∃ P : (∀ x : Fin j × A, V x.2) ≃ₗ[ℚ_[p]] Fin j → M, ∀ σ v, P (fun x => ρ x.2 σ (v x)) = (u σ).compLeft _ (P v) := by
  let e : M ≃ₗ[ℚ_[p]] ∀ x, V x := .ofBijective (.pi B) ⟨(injective_iff_map_eq_zero _).2 fun v o => i v (congrFun o), fun y => (s y).imp fun v o => funext o⟩
  refine ⟨fun σ => e.symm.toLinearMap ∘ₗ (.pi fun x => ρ x σ ∘ₗ .proj x) ∘ₗ e.toLinearMap, fun σ x v => congrFun (e.apply_symm_apply _) x, fun j =>
    ⟨⟨⟨⟨fun v l => e.symm fun x => v (l, x), fun v w => funext fun l => e.symm.map_add (fun x => v (l, x)) fun x => w (l, x)⟩, fun c v => funext fun l => e.symm.map_smul c fun x => v (l, x)⟩, fun v x => e (v x.1) x.2,
      fun v => funext fun x => congrFun (e.apply_symm_apply fun y => v (x.1, y)) x.2, fun v => funext fun l => e.symm_apply_apply (v l)⟩,
      fun σ v => funext fun l => congrArg e.symm (funext fun x => congrArg (ρ x σ) (congrFun (e.apply_symm_apply fun x => v (l, x)) x).symm)⟩⟩
theorem sectionNine_lemma3 [Fintype A] [∀ x, FiniteDimensional ℚ_[p] (V x)] (P : (∀ x, V x) ≃ₗ[ℚ_[p]] M) {ν : A → ℕ} : ((∀ x, finrank ℚ_[p] (V x) = 2 * ν x) → finrank ℚ_[p] M = 2 * ∑ x, ν x) ∧
    ∀ (ρ : ∀ x, End ℚ_[p] (V x)) (G : End ℚ_[p] M) (c : ℂ_[p]), (∀ v, P (fun x => ρ x (v x)) = G (P v)) → (∀ x, algebraMap _ ℂ_[p] (ρ x).det = c ^ ν x) → algebraMap _ ℂ_[p] G.det = c ^ ∑ x, ν x := by
  refine ⟨fun h => by rw [← P.finrank_eq, finrank_pi_fintype, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => h x, fun ρ G c o h => ?_⟩
  rw [show G = P.toLinearMap ∘ₗ (.pi fun x => ρ x ∘ₗ .proj x) ∘ₗ P.symm.toLinearMap from LinearMap.ext fun v => ((o _).trans (congrArg G (P.apply_symm_apply v))).symm, LinearMap.det_conj, det_pi_comp_proj, map_prod, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun x _ => h x
theorem sectionNine_lemma10 {n : ℕ} (P : (∀ x, V x) →ₗ[ℚ_[p]] M) (ι : M →ₗ[ℚ_[p]] Fin r → U) (κ : U →ₗ[ℚ_[p]] Z) (f : Fin n → Fin r → Z →ₗ[ℚ_[p]] E) (h : LinearIndependent ℚ_[p] fun q => ∑ i, f q i ∘ₗ .proj i ∘ₗ (κ.compLeft _ ∘ₗ ι) ∘ₗ P) :
    LinearIndependent ℚ_[p] fun q => ∑ i, (f q i ∘ₗ κ) ∘ₗ .proj i ∘ₗ ι := by
  refine Fintype.linearIndependent_iff.2 fun c o => Fintype.linearIndependent_iff.1 h c (LinearMap.ext fun v => ?_)
  simpa using LinearMap.congr_fun o (P v)
theorem l8_sc (f : End ℚ_[p] M) (l : Fin j) (v) : Pi.single l (f v) = f.compLeft _ (Pi.single l v) := funext fun l' => (Pi.apply_single (fun _ => f) (fun _ => f.map_zero) l v l').symm
theorem sectionNine_lemma14 (f : (Fin j → M) →ₗ[ℚ_[p]] Z) (W : Submodule ℚ_[p] Z) (h : ∀ l v, f (Pi.single l v) ∈ W) (v) : f v ∈ W := by
  rw [← Finset.univ_sum_single v, map_sum]; exact sum_mem fun l _ => h l _
theorem sectionNine_lemma5 (f : (Fin j → M) →ₗ[ℚ_[p]] Z) (π : Z ≃ₗ[ℚ_[p]] Z) (c : ℤ) (h : ∀ l v, π (f (Pi.single l v)) = c • f (Pi.single l v)) (v) : π (f v) = c • f v := by
  rw [← Finset.univ_sum_single v, map_sum, map_sum, Finset.smul_sum]; exact Finset.sum_congr rfl fun l _ => h l _
theorem l8_st {Y : Cy p (Au p) E} {L : Submodule (RationalSubfieldOfPadics p) (U →ₗ[ℚ_[p]] E)} {ι : (Fin j → M) →ₗ[ℚ_[p]] Fin r → U} {u : Au p → End ℚ_[p] M} {d s ϖ : End ℚ_[p] M} {t : (End ℚ_[p] E)ˣ} {b : ℕ}
    (b1 : IsLatticePreservingMatrix L ι (d.compLeft _) 1) (b2 : IsLatticePreservingMatrix L ι (s.compLeft _) t⁻¹.1) (eL : ∀ z ∈ L, ∀ i, z ∘ₗ .proj i ∘ₗ ι ∈ Y.EquivariantMaps₂ fun σ => (u σ).compLeft _)
    (w : ∃ (N : ℕ) (c : Fin N → RationalSubfieldOfPadics p) (k l : Fin N → ℕ), ∀ j ∈ Y.EquivariantMaps₂ u, j ∘ₗ ϖ = ∑ i, c i • (t⁻¹ ^ (b * k i)).1 ∘ₗ j ∘ₗ (s ^ (b * k i) * d ^ l i)) (i) :
    ∀ z ∈ L, ∃ y : Fin r → L, z ∘ₗ .proj i ∘ₗ ι ∘ₗ ϖ.compLeft _ = ∑ i, (y i).1 ∘ₗ .proj i ∘ₗ ι := fun z o => by
  obtain ⟨N, q, x, y, w⟩ := w
  have pc (f : End ℚ_[p] M) (n : ℕ) : (f.compLeft (Fin j) : End ℚ_[p] _) ^ n = (f ^ n).compLeft _ := n.rec rfl fun n o => by rw [pow_succ, o, pow_succ]; rfl
  refine (exists_sum_comp_proj_eq_sum b1 b2 q (b * x ·) y o i).imp fun _ => .trans (LinearMap.pi_ext fun l v => ?_)
  refine ((congrArg (z <| ι · i) (l8_sc ϖ l v).symm).trans (LinearMap.congr_fun (w ((z ∘ₗ .proj i ∘ₗ ι) ∘ₗ LinearMap.single ℚ_[p] (fun _ => M) l) fun σ m => LinearMap.ext fun v => (congrArg (z <| ι · i) (l8_sc _ l v)).trans (LinearMap.congr_fun (eL z o i σ m) _)) v)).trans ?_
  simp only [LinearMap.sum_apply, pc, Units.val_pow_eq_pow_val]
  exact Finset.sum_congr rfl fun s _ => congrArg (fun v => q s • (t⁻¹.1 ^ (b * x s)) (z (ι v i))) (l8_sc _ l v)
theorem l8_end {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {T : PicardTorsionBasis p Ω F} {ι : (Fin (j + 1) → M) →ₗ[ℚ_[p]] Fin r → Fin T.w → ℚ_[p]} (i' : Injective ι) {ϖ g : End ℚ_[p] M} {φ : Fin r → Fin r → Pic Ω F →+ Pic Ω F} {n : Fin r → ℤ} (n1 : ∀ i, n i ≠ 0)
    (hc : ∀ i v, ∑ l, φ i l (T.b (ι v l)) = T.b (n i • ι (ϖ ∘ v) i)) {s : ConstantPreservingAut₃ Ω F} (hK : ∀ i l x, φ i l (Pic.push s x) = Pic.push s (φ i l x)) (e3 : ∀ v i, ι (g ∘ v) i = ms T s (ι v i)) : Commute ϖ g := by
  have z (v i) : T.b (n i • ι (ϖ ∘ g ∘ v) i) = T.b (n i • ι (g ∘ ϖ ∘ v) i) := by
    rw [← hc, e3 (ϖ ∘ v), ← map_zsmul (ms T s), ← PadicSections.G.EquivariantMatrixRingMap.spec, ← hc, map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [e3, ← PadicSections.G.EquivariantMatrixRingMap.spec, hK]
  have m (y : ℚ_[p]) (i) (f : End ℚ_[p] (Fin (j + 1) → M)) (v) : y • n i • ι (f v) i = n i • ι (f (y • v)) i := by rw [map_smul, map_smul, smul_comm]; rfl
  exact LinearMap.ext fun v => congrFun (i' (a₁ := (ϖ * g).compLeft _ fun _ => v) (a₂ := (g * ϖ).compLeft _ fun _ => v) (funext fun i =>
    smul_right_injective _ (n1 i) (tb_eq_of_forall_smul_eq T fun y => (congrArg T.b (m y i ((ϖ * g).compLeft _) fun _ => v)).trans ((z (y • fun _ => v) i).trans (congrArg T.b (m y i ((g * ϖ).compLeft _) fun _ => v)).symm)))) 0
theorem sectionNine_lemma12 (p2 : p ≠ 2) [FiniteDimensional ℚ_[p] M] {Y : Cy p (Au p) E} {L : Submodule (RationalSubfieldOfPadics p) (U →ₗ[ℚ_[p]] E)} {ι : M →ₗ[ℚ_[p]] U} {ρ d s t m S} (h : Pq Y L ι ρ d s t m S) (rb : ∀ σ ∈ Y.H, Bijective (ρ σ)) :
    ∃ ν, finrank ℚ_[p] M = 2 * ν ∧ ∃ y : Fin (4 * ν) → L, LinearIndependent ℚ_[p] fun i => (y i).1 ∘ₗ ι := by
  obtain ⟨c1, r, N, c2, c3, c4, c5, c6⟩ := h
  obtain ⟨f1, -, f2⟩ := ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.span_iSup_eq_equivariant_and_finrank (C := Y) ρ rb d m r c1 N c3 c4 c5 fun i => ⟨(c6 i).1, (c6 i).2.elim fun _ u j v => ⟨(u.2 j v).1, (u.2 j v).2.1, (u.2 j v).2.2.1⟩⟩
  obtain ⟨ν, hν⟩ : 2 ∣ finrank ℚ_[p] M := f1 ▸ ((((Fact.out : p.Prime).even_sub_one p2).mul_left _).mul_left _).two_dvd
  obtain ⟨y, y1, y2⟩ := exists_linearIndependent_mem_of_rank_span _ (4 * ν) (f2.trans (by omega))
  choose y' y3 y4 using fun q => (iSup_le fun i j o => (c2 i j o).imp fun _ u => ⟨u.1, u.2.symm⟩ : _ ≤ L.map ((LinearMap.lcomp ℚ_[p] _ ι).restrictScalars _)) (y1 q)
  obtain rfl := funext y4
  exact ⟨ν, hν, fun q => ⟨_, y3 q⟩, y2⟩
end
end ProPGrothendieck.ProPGrothendieckLemmas.L
