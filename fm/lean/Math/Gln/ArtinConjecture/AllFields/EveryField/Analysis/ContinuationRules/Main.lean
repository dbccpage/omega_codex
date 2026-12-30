import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ContinuationRules.Continuation
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ContinuationRules.Uniqueness
noncomputable section
namespace ArtinAllFields.EF.An.ContinuationRules
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa Filter
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Witt)
open _root_.ArtinAllFields.EF.Op (mu)
open scoped MC
open MC (𝕆)
variable {p N M : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] [NeZero M] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {R R' C : Type}
  [CommRing R] [IsCNL R] [PComplete p R] [Algebra (Z2 p) R] [CommRing R'] [IsCNL R'] [PComplete p R'] [Algebra (Z2 p) R']
  [NormedField C] [NormedAlgebra ℂ_[p] C] [NormedAlgebra (PadicAlgCl p) C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [CompleteSpace C]
  {𝒯 𝒯' : Torus K} {F : Model 𝔈 K} {s : Bool} {b : ℤ} {φ : GL (Fin N) K → R} {ω : Rˣ} {Θ Θ' : MC.𝔸 R 𝒯.G} {x : BanachAlgebraPoint p R C} {f f' : Chars 𝒯.G C → x.A}

theorem z2_𝕆 (z : Z2 p) : algebraMap R (𝕆 R) (algebraMap _ R z) = algebraMap _ (𝕆 R) z := rfl

theorem spec_vec (hφ : EF.Op.IsCont (maximalIdeal R) φ) (α) :
    𝒯.E.spec (algebraMap R (𝕆 R)) (mu F s 𝒯.S R (algebraMap R _ ∘ φ) α) = mu F s 𝒯.S (𝕆 R) (algebraMap (𝕆 R) _ ∘ algebraMap R _ ∘ φ) α :=
  map_vec (S := 𝒯.S) (S' := 𝒯.S) 𝒯.E.isHom_id (fun _ => rfl) (algebraMap R (𝕆 R)) z2_𝕆 hφ α

theorem continues_of (hφ : EF.Op.IsCont (maximalIdeal R) φ) (e : 𝒯.Ext F s φ Θ) {α l c} {z : Kˣ} (hz : (z : K) = p) (u : IsUnit (mu F s 𝒯.S R (algebraMap R _ ∘ φ) α))
    (a : An.IsScal C F 𝒯.S s b x.ι l c (algebraMap R _ ∘ φ)) (k : An.Cont 𝔈 𝒯.S s b x.ι l c (ω.val • of (𝕆 R) (𝒯.S.π z ^ N)) (e.m.edge e.θ) f) :
    𝒯.Continues F s b φ ω Θ x f := by
  have a' := scal_norm x.pt.point a (α := α) (l' := 𝒯.E.spec (algebraMap R (𝕆 R)) (Ring.inverse (mu F s 𝒯.S R (algebraMap R _ ∘ φ) α)))
    (by rw [← spec_vec hφ, ← map_mul, Ring.inverse_mul_cancel _ u, map_one])
  exact ⟨e, α, z, hz, u, a', cont_scal x.pt.point k a a' (α := α) (by rw [← spec_vec hφ]; exact u.map _)⟩

section
variable (j : R →+* R') [IsLocalHom j]
theorem map_alg (a) : MC.𝕆.map j (algebraMap R _ a) = algebraMap R' _ (j a) := by simp only [← MC.𝕆.of_C, MC.𝕆.map_of, PowerSeries.map_C]
theorem map_z2 (hj : ∀ z : Z2 p, j (algebraMap _ R z) = algebraMap _ R' z) (z : Z2 p) : MC.𝕆.map j (algebraMap _ (𝕆 R) z) = algebraMap _ (𝕆 R') z := by
  simp only [← z2_𝕆, map_alg, hj]
theorem map_fun : MC.𝕆.map j ∘ algebraMap R (𝕆 R) ∘ φ = algebraMap R' (𝕆 R') ∘ j ∘ φ := by simp only [Function.comp_def, map_alg]
theorem map_cen (π : 𝒯.G →ₜ* 𝒯'.G) (g) : push _ π (mapCoeff _ (MC.𝕆.map j) (ω.val • of (𝕆 R) g)) = (ω.map j : R'ˣ).val • of (𝕆 R') (π g) := by
  simp only [Algebra.smul_def, IsScalarTower.algebraMap_apply R (𝕆 R) (MC.𝔸 R 𝒯.G), IsScalarTower.algebraMap_apply R' (𝕆 R') (MC.𝔸 R' 𝒯'.G),
    map_mul, mapCoeff_algebraMap, mapCoeff_of, push_of, AlgHom.commutes, map_alg, Units.coe_map, MonoidHom.coe_coe]
end

variable (h : 𝒯.Continues F s b φ ω Θ x f)
include h

theorem continues_unique (h' : 𝒯.Continues F s b φ ω Θ x f') : Set.EqOn f f' (𝒯.dom C s b) := by
  obtain ⟨e, α, z, hz, u, a, k⟩ := h
  obtain ⟨e', β, z', hz', -, a', k'⟩ := h'
  rw [Units.ext (hz'.trans hz.symm), edge_eq e' e u 1 (one_smul _ _).symm, one_smul] at k'
  generalize 𝒯.E.spec (algebraMap R (𝕆 R)) _ = l at a k
  generalize 𝒯.E.spec (algebraMap R (𝕆 R)) _ = l' at a' k'
  refine fun χ ⟨m, hm, i⟩ => sub_eq_zero.1 (((k.hol m hm).sub (k'.hol m hm)).eq_zero_far (𝔈 := 𝔈) 𝒯.alone (cmType_ne F) hm ?_ χ i)
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
  have : IsUltrametricDist C := .of_normedAlgebra ℚ_[p]
  filter_upwards [a.value, a'.value, k.value, k'.value, MeasureScalarRules.of_near ((𝒯.E.val_mul x.pt.point k.isOver (a'.isOver.choose_spec α).isOver).and
    (𝒯.E.val_mul x.pt.point k'.isOver (a.isOver.choose_spec α).isOver))] with y a a' v v' m _
  have sw (l l' t m : 𝒯.E.𝔸 (𝕆 R)) : l * t * (l' * m) = l' * t * (l * m) := by rw [mul_mul_mul_comm, mul_comm l, mul_mul_mul_comm]
  have alg {c c' t t' m m' o : x.A} (u : IsUnit c) (a : c = c * m) (b : c = c' * m') (e : t * m' = t' * m) : o * c * t - o * c' * t' = 0 := by
    rw [u.mul_eq_left.1 a.symm] at e; linear_combination o * t * b + o * c' * e
  rw [sw l] at m
  rw [v, v']; exact alg a.1 (a.2 α) (a'.2 α) (m.1.symm.trans m.2)

theorem continues_add (h' : 𝒯.Continues F s b φ ω Θ' x f') (hφ : EF.Op.IsCont (maximalIdeal R) φ) : 𝒯.Continues F s b φ ω (Θ + Θ') x (f + f') := by
  obtain ⟨e, α, z, hz, u, a, k⟩ := h
  obtain ⟨e', β, z', hz', -, a', k'⟩ := h'
  rw [Units.ext (hz'.trans hz.symm), maps_eq e'.m e.m] at k'
  have E := e'.eq
  rw [u_eq e e' u, maps_eq e'.m e.m] at E
  have := cont_add x.pt.point k (cont_scal x.pt.point k' a' a (α := α) (by rw [← spec_vec hφ]; exact u.map _))
  rw [← map_add] at this
  exact ⟨⟨e.m, e.θ + e'.θ, e.u, e.unit, e.supp, e.vec, by rw [map_add, mul_add, ← e.eq, ← E]⟩, α, z, hz, u, a, this⟩

theorem continues_smul (m : Two.Maps 𝒯.E R 𝒯.d) (a : MC.𝕀 R 𝒯.G) (c : 𝕆 R) :
    𝒯.Continues F s b φ ω (c • (m.mc (Two.of _ _ a) * Θ)) x fun χ => x.ι c * ev (x.ι.comp (MC.𝕆.of R)) a χ * f χ := by
  obtain ⟨⟨m', θ, v, un, su, vec, rfl⟩, α, z, hz, u, sc, k⟩ := h
  obtain rfl := maps_eq m m'
  refine ⟨⟨m, m.away c * (Two.of _ _ a * θ), v, un, su, vec, ?_⟩, α, z, hz, u, sc, ?_⟩
  · rw [map_mul, map_mul, m.mc_away 𝒯.d_eq, Algebra.smul_def, mul_left_comm _ v, mul_left_comm _ v]
  have := cont_smul x.pt.point (cont_smul x.pt.point k (mapCoeff _ (MC.𝕆.of R) a)) (algebraMap _ _ c)
  have i : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
  have i' : IsUltrametricDist C := .of_normedAlgebra ℚ_[p]
  simp only [ev_algebraMap (p := p), ev_mapCoeff (p := p), ← IsScalarTower.algebraMap_apply (𝕆 R)] at this
  simp only [RingHom.map_mul, m.edge_away 𝒯.d_eq, m.edge_of, mul_assoc]
  exact this

theorem continues_div {a : R} (e : Θ = a • Θ') (ext : 𝒯.Ext F s φ Θ') (reg : IsRegular a) (cl : Topology.IsClosedEmbedding (x.baseRingHom₂ a * ·)) :
    ∃ f', 𝒯.Continues F s b φ ω Θ' x f' ∧ ∀ χ ∈ 𝒯.dom C s b, f χ = x.baseRingHom₂ a * f' χ := by
  obtain ⟨y, α, z, hz, u, sc, k⟩ := h
  rw [edge_eq y ext u (algebraMap R _ a) (e.trans (algebraMap_smul _ _ _).symm)] at k
  obtain ⟨f', k, e⟩ := cont_div x.pt.point F 𝒯.alone k (isLeftRegular_iff_isRegular.1 fun x y k =>
    Module.Flat.isSMulRegular_of_isRegular (M := 𝕆 R) reg (by simpa only [Algebra.smul_def] using k)) cl
  exact ⟨f', ⟨ext, α, z, hz, u, sc, k⟩, fun χ ⟨m, hm, i⟩ => e m hm χ i⟩

theorem continues_map (hφ : EF.Op.IsCont (maximalIdeal R) φ) (π : 𝒯.G →ₜ* 𝒯'.G) (e : ∀ z, π (𝒯.S.π z) = 𝒯'.S.π z) (d : ∀ g, 𝒯'.d (π g) = 𝒯.d g)
    (j : R →+* R') [IsLocalHom j] (hj : ∀ z : Z2 p, j (algebraMap _ R z) = algebraMap _ R' z) {x' : BanachAlgebraPoint p R' C} (r : x.A →A[C] x'.A)
    (hr : ∀ a, r (x.ι a) = x'.ι (MC.𝕆.map j a))
    (ht : ∀ᶠ y in farOn C 𝔈 𝒯'.S s b, ∀ α, tn F s (r ∘ x.ι ∘ algebraMap R _ ∘ φ) y.1 α = r (tn F s (x.ι ∘ algebraMap R _ ∘ φ) y.1 α)) :
    𝒯'.Continues F s b (j ∘ φ) (ω.map j) (ch π (MC.𝕆.map j) Θ) x' fun χ => r (f (χ.comp π)) := by
  obtain ⟨y, α, z, hz, u, a, k⟩ := h
  have mv := map_vec (F := F) (s := s) (isHom e d) e j hj hφ
  obtain ⟨y', E⟩ := ext_map e d j y hφ hj mv
  have c : EF.Op.IsCont (maximalIdeal (𝕆 R)) (algebraMap R (𝕆 R) ∘ φ) := MeasureScalarRules.cont_map hφ _ (Ideal.map_le_iff_le_comap.1 MC.𝕆.maximalIdeal_eq.ge)
  obtain ⟨a, k⟩ := cont_map x.pt.point (isHom e d) e (MC.𝕆.map j) (map_z2 j hj) k a c x'.pt.point r hr ht
  rw [map_fun] at a
  rw [← E, map_cen, map_pow π, e] at k
  have u := u.map (Edge.map (isHom e d) j)
  rw [mv] at u
  have c : EF.Op.IsCont (maximalIdeal R') (j ∘ φ) := MeasureScalarRules.cont_map hφ j fun a m => Ideal.mem_comap.2 (map_nonunit j a m)
  generalize Edge.map (isHom e d) (MC.𝕆.map j) _ = l at a k
  have := continues_of c y' hz u a k
  exact this

theorem continues_push (hφ : EF.Op.IsCont (maximalIdeal R) φ) (π : 𝒯.G →ₜ* 𝒯'.G) (e : ∀ z, π (𝒯.S.π z) = 𝒯'.S.π z) (d : ∀ g, 𝒯'.d (π g) = 𝒯.d g) :
    𝒯'.Continues F s b φ ω (push _ π Θ) x fun χ => f (χ.comp π) := by
  have i : MC.𝕆.map (.id R) = .id _ := by ext; simp
  have := continues_map h hφ π e d (.id R) (fun _ => rfl) (x' := x) (.id _ _) (fun _ => by rw [i]; rfl) (.of_forall fun _ _ => rfl)
  rw [i, show ch π (.id _) Θ = push _ π Θ from congrArg (push _ π) (mapCoeff_id Θ)] at this
  exact this

end ArtinAllFields.EF.An.ContinuationRules
