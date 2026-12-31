import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Conormal.RestrictionPencil
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Law.Adjugate
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Theorems.Pencil
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃
open ArtinSoluble ArtinSoluble.CA Gal Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {S' : F'.Lev} {ψ : F.G → ZMod p} {n m : ℕ} {b : Frame F} {j : Fin (n + 1)}
namespace Pencil
open scoped Matrix SelmerMatrixPencil
variable {Λ Λ' D : Type} [CommRing Λ] [CommRing Λ'] [CommRing D] [IsLocalRing D] {𝓔 : Eis Λ S.U₀} {𝓔' : Eis Λ' S'.U₀}
  {h : S.HasStep S' ψ} {Pn : Pencil 𝓔 m} {Pn' : Pencil 𝓔' m} {ret : Λ' →+* Λ} {y : Point Λ}

variable (Pn) in
theorem exists_triple_field {𝔤} (good : 𝓔.Good 𝔤) : ∃ (k : Type) (_ : Field k) (f : Λ →+* k) (γ : _), RingHom.ker f = 𝔤 ∧ (p : k) = 0 ∧
    Pn.IsTriple f γ ∧ ∀ a, γ a = 0 ↔ 𝓔.dL a ∈ 𝔤 := by
  obtain ⟨k, _, f, rfl⟩ : ∃ (k : Type) (_ : Field k) (f : Λ →+* k), RingHom.ker f = 𝔤 :=
    have := good.prime; ⟨𝔤.ResidueField, inferInstance, _, 𝔤.ker_algebraMap_residueField⟩
  obtain ⟨hp, l, l'⟩ := Pn.J_le.1 good.le
  have p0 : (p : k) = 0 := by simpa using hp
  have g : 𝓔.Good ((maximalIdeal k).comap f) := by rwa [maximalIdeal_eq_bot]
  obtain ⟨γ, t⟩ := Pn.exists_triple (Ideal.span_le.2 (Set.pair_subset l (Ideal.mul_mem_left _ _ l'))) g
  obtain ⟨c, e⟩ := t.mod_p g
  simp only [p0, zero_dvd_iff, sub_eq_zero] at e
  exact ⟨k, _, f, γ, rfl, p0, t, by simp [e]⟩

theorem IsTriple.sec {f : Λ →+* D} {γ} (t : Pn.IsTriple f γ) {𝔤} (good : 𝓔.Good 𝔤) {a} (ha : 𝓔.dL a ∉ 𝔤) (a') :
    ∃ s ∉ 𝔤, ∃ r, f s * γ a' = f r * γ a := by
  obtain ⟨k, _, z, γ₀, rfl, p0, t₀, iff⟩ := Pn.exists_triple_field good
  obtain ⟨n, B, B₁, P, ⟨c, det⟩, eB, H⟩ : ∃ (n : ℕ) (B B₁ : Matrix (Fin n) (Fin n) Λ) (P : S.U₀ → Matrix (Fin n) (Fin n) Λ),
      Associated B.det 𝓔.L ∧ B₁.map z = (B.map z)ᵀ ∧ ∀ {D : Type} [CommRing D] {f : Λ →+* D} {γ}, Pn.IsTriple f γ →
        ∃ x y, B.map f *ᵥ x = 0 ∧ B₁.map f *ᵥ y = 0 ∧ ∀ a, γ a = y ⬝ᵥ (P a).map f *ᵥ x := by
    obtain ⟨n, B, B₁, w, u, s, u', s', pr, h, h', eB⟩ := IwasawaFiniteMaps.exists_matrices Pn
    obtain ⟨P, H⟩ := IwasawaFiniteMaps.tri_form Pn.isRep Pn.f1 Pn.l1 h h'
    refine ⟨n, _, B₁.map Pn.f, fun a => (P a).map Pn.f, Pn.det₂ pr, eB (z.comp Pn.f) p0, fun t => ?_⟩
    obtain ⟨-, Γ, t, e⟩ := IwasawaFiniteMaps.isTriple_iff.1 t
    obtain ⟨x, y, hx, hy, e', -⟩ := H t
    exact ⟨x, y, hx, hy, fun a => (e a).trans (e' a a.2.1)⟩
  obtain ⟨i, j, ne⟩ : ∃ i j, z (B.adjugate i j) ≠ 0 := by
    by_contra! all
    have : z B.det = 0 := (Ideal.mul_unit_mem_iff_mem (RingHom.ker z) c.isUnit).1 (det ▸ (Pn.J_le.1 good.le).2.1)
    simp [Eis.dL, ← det, this, ConeAux.der_det, Matrix.trace, Matrix.mul_apply, all] at ha
  have ne' : z (B.adjugate i j * B₁.adjugate j i) ≠ 0 := by
    rw [map_mul, ← ContinuationLaws.adj_map (B := B₁), eB, ← Matrix.adjugate_transpose, Matrix.transpose_apply, ContinuationLaws.adj_map]
    exact mul_ne_zero ne ne
  obtain ⟨T, key⟩ : ∃ T : S.U₀ → Λ, ∀ {D : Type} [CommRing D] {f : Λ →+* D} {γ}, Pn.IsTriple f γ →
      ∃ c, ∀ a, f (B.adjugate i j * B₁.adjugate j i) * γ a = c * f (T a) := by
    refine ⟨fun a => ∑ l, ∑ r, B₁.adjugate l i * P a l r * B.adjugate r j, fun {D} _ f γ t => ?_⟩
    obtain ⟨x, y, hx, hy, e⟩ := H t
    refine ⟨x i * y j, fun a => ?_⟩
    simp only [e, dotProduct, Matrix.mulVec, map_sum, Finset.mul_sum, map_mul, Matrix.map_apply]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => ?_
    linear_combination f (P a l r) * congrArg₂ HMul.hMul (ContinuationLaws.adj_right hx i j r) (ContinuationLaws.adj_right hy j i l)
  generalize B.adjugate i j * B₁.adjugate j i = α at key ne'
  obtain ⟨c₀, e₀⟩ := key t₀
  obtain ⟨c, e⟩ := key t
  refine ⟨α * T a, ?_, α * T a', by simp only [map_mul]; linear_combination f (T a) * e a' - f (T a') * e a⟩
  rw [RingHom.mem_ker, map_mul]
  exact mul_ne_zero ne' (right_ne_zero_of_mul (e₀ a ▸ mul_ne_zero ne' (mt (iff a).1 ha)))

namespace IsRes
variable (R : IsRes h Pn Pn' ret)
include R

theorem dvd : 𝓔.L ∣ ret 𝓔'.L ∧ 𝓔.L₁ ∣ ret 𝓔'.L₁ := by
  obtain ⟨φ, U⟩ := IwasawaFiniteMaps.exists_under R
  simp only [← Ideal.span_singleton_le_span_singleton, ← Set.image_singleton (f := ret), ← Ideal.map_span]
  rw [Pn.L_eq, Pn.L₁_eq, Pn'.L_eq, Pn'.L₁_eq, Ideal.map_map, Ideal.map_map, U.comm, ← Ideal.map_map, ← Ideal.map_map,
    U.map_selIdeal_eq Pn'.isRep, U.map_selIdeal_eq Pn'.isRep₁, U.M, U.M₁]
  exact ⟨Ideal.map_mono (IwasawaFiniteMaps.selIdeal_res_le h.step.le _ _), Ideal.map_mono (IwasawaFiniteMaps.selIdeal_res_le h.step.le _ _)⟩

theorem versalAt (hp : (p : Λ) ∈ y.ker)
    (v : IsVersal (Iwasawa Pn.A S.LevelClassGroup) S' ((Pn.M.base (y.comap Pn.f).k).comp (Fld.res h.step.le).toMonoidHom) {g | ∃ v, Wild v ∧ g ∈ Dec v}) :
    Pn'.VersalAt S' (y.comap ret) ∅ := by
  obtain ⟨φ, U⟩ := IwasawaFiniteMaps.exists_under R
  have := U.loc
  rw [VersalAt, Set.empty_union]
  exact IwasawaFiniteMaps.isVersal_restrict (k := y.k) U.fin (U.comp y.f) (U.M_map y.f) v

theorem corank_le (hp : (p : Λ) ∈ y.ker) {a : S.U₀} (ha : S.kummerClass a = ψ) (order : 𝓔.der a (𝓔.dL a) ∉ y.ker) :
    Pn'.corank (y.comap ret) ≤ 2 := by
  obtain ⟨φ, U⟩ := IwasawaFiniteMaps.exists_under R
  have p0 : (p : y.k) = 0 := by simpa using hp
  have : CharP y.k p := (CharP.charP_iff_prime_eq_zero Fact.out).2 p0
  have p1 := IwasawaFiniteMaps.series_p (p := p) (k := y.k)
  obtain ⟨η, hη, e⟩ := SelmerMatrixPencil.exists_lift Pn.hypU a
  obtain ⟨α, α0, tw⟩ := IwasawaFiniteMaps.exists_arc (y.f.comp Pn.f) hη
  rw [funext e] at tw
  obtain ⟨n, B, w, P⟩ := Pn.exists_matrix
  obtain ⟨n', B', w', P'⟩ := Pn'.exists_matrix
  by_contra! lt
  have d1 := IwasawaFiniteMaps.pow_dvd_det (k := y.k) PowerSeries.C (Q := (α.comp φ).mapMatrix B') (Q₀ := B'.map ((y.f.comp ret).comp Pn'.f))
    (t := PowerSeries.X ^ p) (fun i j => by
      have := IwasawaFiniteMaps.dvd_of_derivative (p := p) (U.isTw (ha ▸ tw) p1 (B' i j))
      rw [α0] at this; rw [U.comp]; exact this) ((Pn'.rank_add_corank P' (y.comap ret)).trans (Fintype.card_fin _))
  have k := IwasawaFiniteMaps.kida Pn.isRep h.step h.mem α p1
  rw [← U.M, ← U.map_selIdeal_eq Pn'.isRep, MatRep.selmerDetIdeal, MatRep.selmerDetIdeal, P.symbolIdeal_eq, P'.symbolIdeal_eq] at k
  simp only [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow] at k
  rw [← RingHom.map_det] at d1
  have d3 := ((pow_dvd_pow _ lt).trans d1).trans (Ideal.span_singleton_le_span_singleton.1 k.ge)
  rw [pow_right_comm, IsIntegrallyClosed.pow_dvd_pow_iff (Fact.out : p.Prime).ne_zero] at d3
  have step {x} (r : ℕ) (d : PowerSeries.X ^ (r + 1) ∣ α x) : y.f (Pn.f x) = 0 ∧ PowerSeries.X ^ r ∣ α (Pn.der a x) :=
    ⟨(α0 x).symm.trans (PowerSeries.X_dvd_iff.1 ((dvd_pow_self _ r.succ_ne_zero).trans d)),
      ((IwasawaFiniteMaps.dvd_derivative d).mul_left _).trans (tw.unique (Pn.isTw_der a α p1) p1 x).dvd⟩
  obtain ⟨z0, d2⟩ := step 2 d3
  obtain ⟨z1, d1⟩ := step 1 d2
  obtain ⟨z2, -⟩ := step 0 d1
  obtain ⟨c, det⟩ : Associated (Pn.f B.det) 𝓔.L := by rw [RingHom.map_det]; exact Pn.det₂ P
  obtain ⟨r, hr⟩ := (SelmerMatrixPencil.dvd_iff (p := p)).2 fun _ _ z hp => Pn.der_f z hp a B.det
  simp [Eis.dL, ← det, eq_add_of_sub_eq hr, Pn.der_f y.f p0, z0, z1, z2, p0] at order

theorem act_L (V : StepUnits h) {g : Λ' →+* Λ'} (comm : Pn'.f.map g = Pn'.f.pull V.conj.onCl) :
    Associated (g 𝓔'.L) 𝓔'.L ∧ Associated (g 𝓔'.L₁) 𝓔'.L₁ := by
  obtain ⟨π, Q, Q', _, -, e, inv, eM⟩ := IwasawaFiniteMaps.exists_conj R V comm
  have := Pn'.isDomain
  simp only [← Ideal.span_singleton_eq_span_singleton, ← Set.image_singleton (f := g), ← Ideal.map_span]
  rw [Pn'.L_eq, Pn'.L₁_eq, Ideal.map_map, Ideal.map_map, e, ← Ideal.map_map, ← Ideal.map_map]
  refine ⟨congrArg _ (IwasawaFiniteMaps.selIdeal_fixed Pn'.isRep V.conj π inv eM), congrArg _ (IwasawaFiniteMaps.selIdeal_fixed Pn'.isRep₁ V.conj π inv fun x => ?_)⟩
  have e1 (x) : Pn'.M₁ x = padicIntHom p (Iwasawa Pn'.A S'.LevelClassGroup) (F'.ε x) • Pn'.M x := IwasawaFiniteMaps.M₁_map Pn' (.id _) x
  rw [IwasawaFiniteMaps.M₁_map, eM, e1, Matrix.mul_smul, Matrix.smul_mul, show F'.ε (V.conj.onG x) = F'.ε x by simp [Fld.ε, V.conj.coe_onG]]

theorem act (V : StepUnits h) {f : Λ' →+* D} {g : Λ' →+* Λ'} (comm : Pn'.f.map g = Pn'.f.pull V.conj.onCl) {γ}
    (t : Pn'.IsTriple f γ) : Pn'.IsTriple (f.comp g) (γ ∘ V.act) := by
  obtain ⟨π, Q, Q', _, fin, e, inv, eM⟩ := IwasawaFiniteMaps.exists_conj R V comm
  obtain ⟨⟨a, u⟩, Γ, t, eΓ⟩ := IwasawaFiniteMaps.isTriple_iff.1 t
  refine IwasawaFiniteMaps.isTriple_iff.2 ⟨⟨V.act^[p - 1] a, ?_⟩, fun a => Γ (V.conj.onH a), ?_, fun a => (eΓ _).trans (congrArg Γ (V.act_eq a))⟩
  · rwa [Function.comp_apply, ← Function.iterate_succ_apply' V.act, Nat.succ_eq_add_one, Nat.sub_add_cancel (Fact.out : p.Prime).pos, V.order]
  rw [show (f.comp g).comp Pn'.f = (f.comp Pn'.f).comp π from congrArg f.comp e]
  generalize f.comp Pn'.f = z at t ⊢
  refine ((t.pull (S' := S') V.g _ V.conj.onG V.conj.coe_onG (fun w => (V.conj.lev w).symm) V.conj.mem (IwasawaFiniteMaps.isRep_map Pn'.isRep z)
    False.elim).restrict fin).conj (z.mapMatrix Q) (z.mapMatrix Q') (by rw [← map_mul, inv, map_one]) fun x => ?_
  have := congrArg z.mapMatrix (eM x)
  rwa [map_mul, map_mul] at this

theorem triple (V : StepUnits h) {f : Λ →+* D} {γ} (t : Pn.IsTriple f γ) (unit : ∃ a, IsUnit (γ (V.norm a))) :
    Pn'.IsTriple (f.comp ret) (γ ∘ V.norm) := by
  obtain ⟨φ, U⟩ := IwasawaFiniteMaps.exists_under R
  obtain ⟨-, Γ, t, e⟩ := IwasawaFiniteMaps.isTriple_iff.1 t
  exact IwasawaFiniteMaps.isTriple_iff.2 ⟨unit, _, U.tri t False.elim, fun a => (e _).trans (congrArg Γ (V.norm_eq a))⟩

theorem free (V : StepUnits h) (inert : ∀ w ∈ pPlaces p, ¬ BaseChange₃.Van ψ w) (versal : Pn'.VersalAt S' (y.comap ret) ∅)
    {𝔤} (good : 𝓔.Good 𝔤) (le : 𝔤 ≤ y.ker) : ∃ a, 𝓔.dL (V.norm a) ∉ 𝔤 := by
  obtain ⟨φ, U⟩ := IwasawaFiniteMaps.exists_under R
  obtain ⟨k, _, f, γ, rfl, p0, t, iff⟩ := Pn.exists_triple_field good
  obtain ⟨⟨a, un⟩, Γ, t, e⟩ := IwasawaFiniteMaps.isTriple_iff.1 t
  replace t : IwasawaFiniteMaps.Tri S (f.comp Pn.f) (Pn.M.map (f.comp Pn.f)) True Γ := by
    obtain ⟨n, B, B₁, -, u, s, u', s', -, h, h', -⟩ := IwasawaFiniteMaps.exists_matrices Pn
    obtain ⟨P, H⟩ := IwasawaFiniteMaps.tri_form Pn.isRep Pn.f1 Pn.l1 h h'
    obtain ⟨x, y, -, -, e', k⟩ := H t
    rw [e, e' a a.2.1] at un
    apply k <;> rintro rfl <;> simp at un
  obtain ⟨n, B, B₁, w, u, s, u', s', P, h, h', eB⟩ := IwasawaFiniteMaps.exists_matrices Pn'
  have tw (a) := Pn'.isTw_der a ((f.comp ret).comp Pn'.f) p0
  have v := (Pn'.versal P (show ret p ∈ y.ker from le (by simpa using p0)) versal).of_ker_le (f.comp ret) fun x hx => le (show ret x ∈ _ from hx)
  refine ((U.tri t fun _ => inert).ne_zero Pn'.isRep p0 Pn'.f1 Pn'.l1 h h' _ (fun a => (tw a).der) (fun a => Pn'.tw_M (tw a)) (eB _ p0)
    fun x y (hx : (B.map Pn'.f).map (f.comp ret) *ᵥ x = 0) (hy : y ᵥ* (B.map Pn'.f).map (f.comp ret) = 0) all => ?_).imp
    fun a ne => by rwa [← iff, e, V.norm_eq]
  refine Matrix.vecMulVec_eq_zero.1 (v (Matrix.vecMulVec x y) 0 (zero_mul _) (mul_zero _) (by rw [Matrix.vecMulVec_mul, hy]; simp)
    (by rw [Matrix.mul_vecMulVec, hx]; simp) fun a => ?_).1
  rw [zero_mul, add_zero, Matrix.trace_mul_comm, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  exact (congrArg (y ⬝ᵥ · *ᵥ x) (Matrix.ext fun i j => by exact Pn'.der_f (f.comp ret) p0 a (B i j))).trans (all a)

end IsRes
end Pencil
end ArtinAllFields.EisensteinContinuation₃
