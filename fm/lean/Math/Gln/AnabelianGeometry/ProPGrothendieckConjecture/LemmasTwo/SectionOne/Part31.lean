import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Assembly

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open ProPGrothendieck.CuspidalExtension Module Multiplicative Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc)
private theorem conj_mem_cyc_conj {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] (z r x : D) (h : x ∈ Cyc z) : r * x * r⁻¹ ∈ Cyc (r * z * r⁻¹) := by
  have hc : IsClosed (((Cyc (r * z * r⁻¹)).comap (MulAut.conj r).toMonoidHom : Subgroup D) : Set D) :=
    (Subgroup.isClosed_topologicalClosure _).preimage ((continuous_const.mul continuous_id).mul continuous_const)
  have hl : Subgroup.zpowers z ≤ (Cyc (r * z * r⁻¹)).comap (MulAut.conj r).toMonoidHom := by
    rw [Subgroup.zpowers_le]
    exact Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)
  exact Subgroup.topologicalClosure_minimal _ hl hc h
section
variable {p : ℕ} [Fact p.Prime] {r : ℕ} {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] {S : CuspidalExtension.ProPSurfaceGroup p 0 r P} {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
private theorem map_cusp_part_mem_procyclic_closure {O : Subgroup P} (ρ : O →* D) (hρ : Continuous ρ) (d : AbsoluteGenusZero.Cusp₂ S) (m : ℕ) (hm : ∀ t, d.1 t ∈ O ↔ (p : ℤ_[p]) ^ m ∣ t) (y x : O) (t : ℤ_[p])
    (hy : y.1 = d.1 (p ^ m)) (hx : x.1 = d.1 (p ^ m * t)) : ρ x ∈ Cyc (ρ y) := by
  obtain ⟨i, q, hd⟩ := d.2
  let F : ℤ_[p] → O := fun t => ⟨d.1 (p ^ m * t), (hm _).2 (dvd_mul_right _ _)⟩
  have hF : Continuous F := Continuous.subtype_mk (by
    simp only [hd]
    exact (continuous_const.mul ((S.c i).continuous_toFun.comp (continuous_ofAdd.comp (continuous_const.mul continuous_id)))).mul continuous_const) _
  have hadd : ∀ a b, F (a + b) = F a * F b := fun a b => Subtype.ext (by
    show d.1 _ = d.1 _ * d.1 _
    simp only [hd, mul_add, ofAdd_add, map_mul]
    group)
  have h0 : F 0 = 1 := Subtype.ext (by
    show d.1 _ = 1
    simp [hd])
  have h1 : F 1 = y := Subtype.ext (by
    show d.1 _ = _
    rw [hy, mul_one])
  have hn : ∀ n : ℕ, F n = y ^ n := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih => rw [Nat.cast_succ, hadd, ih, h1, pow_succ]
  have hx' : x = F t := Subtype.ext hx
  rw [hx']
  refine PadicInt.denseRange_natCast.induction_on (p := fun t => ρ (F t) ∈ Cyc (ρ y)) t ?_ ?_
  · exact (Subgroup.isClosed_topologicalClosure _).preimage (hρ.comp hF)
  · intro n
    rw [hn, map_pow]
    exact Subgroup.le_topologicalClosure _ (pow_mem (Subgroup.mem_zpowers _) n)
end
theorem retractionClaim_of_marks (rg : RetractionAndMarks) (rk : OnlyMarksPreserved) : RetractionClaim := by
  intro p _ n l K Ω P E D _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Y O ι hp hAt hLc d ρ hOf hRt
  obtain ⟨-, lk, -, -⟩ := AbsoluteGenusZero.layersGenusZero_holds p n P X.S O hAt.1
  obtain ⟨ρ', hRt', hker, hy⟩ := rg p n P X.S l D Y O hAt d hOf
  have hρ : ρ' = ρ := by
    refine MonoidHom.ext fun y => ?_
    let y' : O := ⟨Y.i (ρ y), hAt.2.1 _⟩
    have h1 : ρ y' = ρ y := hRt.2.1 (ρ y) y' rfl
    have h2 : y * y'⁻¹ ∈ (ρ.ker : Set O) := by
      show ρ (y * y'⁻¹) = 1
      rw [map_mul, map_inv, h1, mul_inv_cancel]
    rw [hRt.2.2, ← hRt'.2.2] at h2
    have h3 : ρ' (y * y'⁻¹) = 1 := h2
    have h4 : ρ' y' = ρ y := hRt'.2.1 (ρ y) y' rfl
    rw [map_mul, map_inv, h4, mul_inv_eq_one] at h3
    exact h3
  subst hρ
  let y0 : O := ⟨AbsoluteGenusZero.gn O d, lk.gm d⟩
  have hw : ∀ j, (fun _ => (-1 : ℤ_[p])) j = AbsoluteGenusZero.ps O (Y.a j) d y0 := by
    intro j
    show -1 = AbsoluteGenusZero.ps O (Y.a j) d (AbsoluteGenusZero.gn O d)
    rw [(lk.ps (Y.a j) d).2.2 d, AbsoluteGenusZero.dv, if_neg (hOf j), if_pos AbsoluteGenusZero.SameCuspClass.rfl, zero_sub]
  obtain ⟨hM, hI⟩ := hy y0 (fun _ => -1) hw ⟨0, isUnit_one.neg⟩
  refine (hI ?_).2 rfl
  obtain ⟨κ, hκ, hκo⟩ := AbsoluteGenusZero.cuspidalActionExists_of_layersGenusZero AbsoluteGenusZero.layersGenusZero_holds p n K Ω P E X hp
  refine rk p 0 (n + 2) K Ω P E X hp (by omega) D Y.i.toMonoidHom (CuspGroups₄ Y.T) ι (map_continuous Y.i) Y.inj hLc (ρ' y0) hM ?_
  have h1K : AbsoluteGenusZero.CuspidalAut.PreservesLayerAndCuspClasses (κ 1) O := by
    rw [map_one]
    refine ⟨?_, fun a => AbsoluteGenusZero.SameCuspClass.rfl⟩
    ext x
    simp [AbsoluteGenusZero.CuspidalAut.mp]
  have hev : ∀ᶠ z in 𝓝 (1 : E × padicAbsGaloisGroup p), AbsoluteGenusZero.CuspidalAut.PreservesLayerAndCuspClasses (κ z.1) O :=
    (continuous_fst.tendsto (1 : E × padicAbsGaloisGroup p)).eventually ((hκo O hAt.1).mem_nhds h1K)
  filter_upwards [hev] with z hz _ c hc
  have hβ : ∀ q, X.j ((κ z.1).1.1 q) = z.1 * X.j q * z.1⁻¹ := (hκ z.1).1
  have h1 : ∀ x, (κ z.1).1.1 (Y.i x) = Y.i (c x) := fun x => X.inj ((hβ _).trans (hc x).symm)
  let y1 : O := ⟨(κ z.1).1.1 y0, hz.mem y0.2⟩
  have h2 : ρ' y1 = c (ρ' y0) := by
    let a : O := ⟨Y.i (ρ' y0), hAt.2.1 _⟩
    have ha : ρ' a = ρ' y0 := hRt.2.1 (ρ' y0) a rfl
    have hk : ρ' (a⁻¹ * y0) = 1 := by rw [map_mul, map_inv, ha, inv_mul_cancel]
    let k' : O := ⟨(κ z.1).1.1 (a⁻¹ * y0 : O), hz.mem (a⁻¹ * y0 : O).2⟩
    have hk' : ρ' k' = 1 := hker (κ z.1) hz (a⁻¹ * y0) k' rfl hk
    let a' : O := ⟨Y.i (c (ρ' y0)), hAt.2.1 _⟩
    have e : y1 = a' * k' := Subtype.ext (by
      show (κ z.1).1.1 y0.1 = Y.i (c (ρ' y0)) * (κ z.1).1.1 ((Y.i (ρ' y0))⁻¹ * y0.1)
      rw [← h1, ← map_mul, mul_inv_cancel_left])
    rw [e, map_mul, hk', mul_one]
    exact hRt.2.1 _ a' rfl
  obtain ⟨m, hm, hmO, -⟩ := lk.cusp d
  obtain ⟨q, hq, hqd⟩ := hz.2 d
  have h3 : (κ z.1).1.1 (AbsoluteGenusZero.gn O d) = q * d.1 (p ^ m * (κ z.1).1.2.1) * q⁻¹ := by
    rw [hm, (κ z.1).2.2.2 d, hqd, mul_comm]
    rfl
  let x : O := ⟨d.1 (p ^ m * (κ z.1).1.2.1), (hmO _).2 (dvd_mul_right _ _)⟩
  have h4 : ρ' x ∈ Cyc (ρ' y0) := map_cusp_part_mem_procyclic_closure ρ' hRt.1 d m hmO y0 x _ hm rfl
  have h5 : y1 = ⟨q, hq⟩ * x * ⟨q, hq⟩⁻¹ := Subtype.ext h3
  refine ⟨ρ' ⟨q, hq⟩, ?_⟩
  rw [← h2, h5, map_mul, map_mul, map_inv]
  exact conj_mem_cyc_conj _ _ _ h4
end ProPGrothendieck.MotivicMarkedExtensions
