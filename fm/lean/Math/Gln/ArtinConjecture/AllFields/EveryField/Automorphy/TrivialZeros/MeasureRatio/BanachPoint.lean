import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.MeasureRatio.FractionCoordinates
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.SectionsCocycles
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ContinuationRules.Main
import Gln.ArtinConjecture.AllFields.EveryField.Companions.LatticeIndependence
noncomputable section
open scoped Classical PowerSeries TensorProduct
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.MeasureRatio.OverconvergentCoordinates
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology
open GreenLemma.ThickeningCoordinates (Thick)
open MC (𝕆)
open scoped MC ArtinAllFields.EF.An
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : L.Loc.Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {𝒯 : Companions₂.Torus K} {t : Bool} {C : Companions₂.CompleteFieldOverPadicComplex p} {m : Emb p K → ℤ}
  {Λ B I : Type} [CommRing Λ] [CommRing B] [Algebra Λ B] [Fintype I] {r : B →+* Λ}
attribute [local instance] Companions₂.HyperplaneSections.qp

theorem exists_alg {k : Type} [Field k] (j : Λ →+* k) (th : Thick (algebraMap Λ B) r) (β : Module.Basis I Λ B) : ∃ (A : Type) (_ : CommRing A) (_ : Algebra k A) (β' : Module.Basis I k A)
    (i : B →+* A) (ρ : A →ₐ[k] k), (∀ a, i (algebraMap Λ B a) = algebraMap k A (j a)) ∧ (∀ n, i (β n) = β' n) ∧ (∀ a, ρ (i a) = j (r a)) ∧ ∀ x, IsNilpotent (x - algebraMap k A (ρ x)) := by
  let _ := j.toAlgebra
  have com (a : Λ) : (1 : k) ⊗ₜ[Λ] algebraMap Λ B a = algebraMap k _ (j a) := (Algebra.TensorProduct.tmul_one_eq_one_tmul a).symm
  obtain ⟨ρ, h⟩ : ∃ ρ : k ⊗[Λ] B →ₐ[k] k, ∀ c a, ρ (c ⊗ₜ a) = c * j (r a) :=
    ⟨Algebra.TensorProduct.lift (.id k k) ⟨j.comp r, fun a => congrArg j (th.inv a)⟩ fun _ _ => .all _ _, fun _ _ => rfl⟩
  refine ⟨k ⊗[Λ] B, inferInstance, inferInstance, β.baseChange k, Algebra.TensorProduct.includeRight.toRingHom, ρ, com, by simp, by simp [h], fun x => ?_⟩
  induction x with
  | zero => simp
  | tmul c a => simpa [h, TensorProduct.tmul_sub, com, smul_sub, TensorProduct.smul_tmul'] using
      (show IsNilpotent ((1 : k) ⊗ₜ[Λ] _) from (th.sub a).neg.map (Algebra.TensorProduct.includeRight (R := Λ) (A := k))).smul c
  | add x y a b => rw [map_add, map_add, add_sub_add_comm]; exact (Commute.all _ _).isNilpotent_add a b

variable [IsCNL Λ] [PComplete p Λ] [IsCNL B] [PComplete p B] [Algebra (L.Loc.Z2 p) B]

theorem exists_banachPoint [IsLocalHom (algebraMap Λ B)] [IsLocalHom r] (th : Thick (algebraMap Λ B) r) (β : Module.Basis I Λ B) {ι : 𝕆 Λ →+* C} (pι : IsPoint ι)
    (z2 : ∀ a : L.Loc.Z2 p, ∃ a' : Λ, algebraMap _ B a = algebraMap Λ B a' ∧ ι (algebraMap Λ _ a') = algebraMap (PadicAlgCl p) C a.1) :
    ∃ (x : EF.An.BanachAlgebraPoint p B C) (ρ : x.A →A[C] C), Module.Finite C x.A ∧ (∀ a : Λ, x.baseRingHom₂ (algebraMap Λ B a) = algebraMap C _ (ι (algebraMap Λ _ a))) ∧
      (∀ a, ρ (x.ι a) = ι (MC.𝕆.map r a)) ∧ Lies (MC.𝕆.map (algebraMap Λ B)) (fun i => algebraMap B _ (β i)) ι x.ι ρ := by
  obtain ⟨A, _, _, β', i, ρ, com, hβ, res, nil⟩ := exists_alg (ι.comp (algebraMap Λ _)) th β
  have := ρ.toRingHom.domain_nontrivial
  have fin := Module.Finite.of_basis β'
  have := IsNoetherianRing.of_finite C A
  obtain ⟨j, z⟩ := (thick_of (f := algebraMap C A) (r := ρ.toRingHom) ρ.commutes nil).nil
  replace z (x) : (algebraMap C A (ρ x) - x) ^ j = 0 := z.le (Ideal.pow_mem_pow (by simp) j)
  obtain ⟨e, ei, eι⟩ := Companions₂.HyperplaneSections.exists_lift β i ((algebraMap C A).comp ι) fun a => (com a).symm
  have hρ (a) : ι (MC.𝕆.map r a) = ρ (e a) := by
    have := (((th.laurent.sub a).map e).map ρ).eq_zero
    rwa [map_sub, map_sub, eι, RingHom.comp_apply, ρ.commutes, sub_eq_zero] at this
  have form (n) (c : I → C) : β'.coord n (∑ i, e (algebraMap B _ (β i)) * algebraMap C A (c i)) = c n := by
    simp only [ei, hβ, mul_comm (β' _), ← Algebra.smul_def, Module.Basis.coord_apply, β'.repr_sum_self]
  let _ := Companions₂.HyperplaneSections.nontriv C
  obtain ⟨nm, na, one, sm⟩ := Companions₂.HyperplaneSections.exists_norm β'
  let _ : NormedCommRing A := { nm.toNormedRing with mul_comm := mul_comm }
  have : IsUltrametricDist A := .isUltrametricDist_of_isNonarchimedean_norm na
  have one : NormOneClass A := ⟨one⟩
  let _ : NormedAlgebra C A := ⟨sm⟩
  let _ := NormedAlgebra.restrictScalars ℂ_[p] C A
  have : IsScalarTower ℂ_[p] C A := .of_algebraMap_eq' rfl
  have := FiniteDimensional.complete C A
  have pt : IsPoint e := Companions₂.HyperplaneSections.isPoint_thick th.laurent (GreenLemma.ThickeningCoordinates.frames𝕆 β) (by simpa only [IsPoint, RingHom.comp_apply, eι, norm_algebraMap'] using pι)
  have pt' : EF.An.IsPt p e := ⟨pt, fun a => by
    obtain ⟨a', h, k⟩ := z2 a
    rw [← EF.An.ContinuationRules.z2_𝕆, ei, h, com, RingHom.comp_apply, k, IsScalarTower.algebraMap_apply (PadicAlgCl p) ℂ_[p] C]; rfl⟩
  exact ⟨⟨A, e, pt'⟩, ⟨ρ, ρ.toLinearMap.continuous_of_finiteDimensional⟩, fin, fun a => (ei _).trans (com a), fun a => (hρ a).symm, one, pι, pt, RingHom.ext eι, ⟨j, z⟩,
    fun n => ⟨⟨β'.coord n, (β'.coord n).continuous_of_finiteDimensional⟩, form n⟩⟩

variable {b : ℤ} (rigid : ∀ σ ∈ cmType K t, b ≤ m σ)

include rigid in
theorem pair_of_cont {A : Type} [NormedCommRing A] [NormedAlgebra C A] [NormedAlgebra ℂ_[p] A] [CompleteSpace A] [IsUltrametricDist A] {ι : B →+* A} (pt : IsPoint ι)
    {l θ θ' : 𝒯.E₀.𝔸 B} {c ω} {g g' : Chars 𝒯.G C → A} (h : EF.An.Cont 𝔈 𝒯.S₀ t b ι l c ω θ g) (h' : EF.An.Cont 𝔈 𝒯.S₀ t b ι l c ω θ' g') :
    Pair 𝔈 𝒯 t m ι (Edge.map 𝒯.hom (.id _) θ) (Edge.map 𝒯.hom (.id _) θ') g g' := by
  refine ⟨by simpa only [𝒯.π₀] using h.hol m rigid, by simpa only [𝒯.π₀] using h'.hol m rigid, Edge.map 𝒯.hom (.id _) l, ?_⟩
  rw [← RingHom.map_mul, ← RingHom.map_mul]
  refine ⟨Edge.isOver_map _ _ h.isOver, Edge.isOver_map _ _ h'.isOver, ?_⟩
  filter_upwards [(Companions₂.Torus.far_le rigid).trans inf_le_right (h.value.and h'.value), Companions₂.Torus.far_near.eventually
    ((Edge.val_map (C := C) 𝒯.E₀ pt 𝒯.hom (.id B) h.isOver).and (Edge.val_map (C := C) 𝒯.E₀ pt 𝒯.hom (.id B) h'.isOver))] with y v k
  rw [k.1, k.2]; exact ⟨_, v⟩

include rigid in
theorem exists_pair {M : L.Loc.Model 𝔈 K} {φ : GL (Fin N) K → B} (hφ : EF.Op.IsCont (IsLocalRing.maximalIdeal B) φ) {ω} {Θ Θ' : MC.𝔸 B 𝒯.G} {x : EF.An.BanachAlgebraPoint p B C} {g g' : Chars 𝒯.G C → x.A}
    (h : 𝒯.an.Continues M t b φ ω Θ x g) (h' : 𝒯.an.Continues M t b φ ω Θ' x g') (μ : EF.An.Two.Maps 𝒯.E B 𝒯.d) :
    ∃ u θ θ', Θ = u * μ.mc θ ∧ Θ' = u * μ.mc θ' ∧ Pair 𝔈 𝒯 t m x.ι (μ.edge θ) (μ.edge θ') g g' := by
  obtain ⟨e, α, z, hz, u, a, k⟩ := h
  obtain ⟨e', β, z', hz', -, a', k'⟩ := h'
  rw [Units.ext (hz'.trans hz.symm)] at k'
  replace k' := EF.An.ContinuationRules.cont_scal x.pt.point k' a' a (α := α) (by rw [← EF.An.ContinuationRules.spec_vec (𝒯 := 𝒯.an) hφ]; exact u.map _)
  obtain ⟨θ, c, d⟩ := Companions₂.LatticeIndependence.exists_two 𝒯.ℓ_eq μ 𝒯.hom e.m e.θ
  obtain ⟨θ', c', d'⟩ := Companions₂.LatticeIndependence.exists_two 𝒯.ℓ_eq μ 𝒯.hom e'.m e'.θ
  refine ⟨e.u, θ, θ', by rw [c]; exact e.eq, by rw [c', ← EF.An.ContinuationRules.u_eq e e' u]; exact e'.eq, ?_⟩
  rw [d, d']; exact pair_of_cont rigid x.pt.point k k'

omit [Algebra (L.Loc.Z2 p) B] in
theorem exists_coords [IsDomain Λ] [IsLocalHom (algebraMap Λ B)] [IsLocalHom r] (th : Thick (algebraMap Λ B) r) (β : Module.Basis I Λ B) {ι₀ : 𝕆 Λ →+* C}
    {A : Type} [NormedCommRing A] [NormedAlgebra C A] [CompleteSpace A] [IsUltrametricDist A] {ι : 𝕆 B →+* A} {ρ : A →A[C] C}
    (h : Lies (MC.𝕆.map (algebraMap Λ B)) (fun i => algebraMap B _ (β i)) ι₀ ι ρ) (μ₀ : EF.An.Two.Maps 𝒯.E Λ 𝒯.d) (μ : EF.An.Two.Maps 𝒯.E B 𝒯.d) {θ θ'} {g g' : Chars 𝒯.G C → A}
    (pr : Pair 𝔈 𝒯 t m ι (μ.edge θ) (μ.edge θ') g g') (γ : Companions₂.Path 𝒯 t C m) {first : Bool} (van : first → g γ.χ = 0 ∧ g' γ.χ = 0)
    (ord : ¬ PowerSeries.X ^ (first.toNat + 1) ∣ γ.jet (ρ ∘ g')) : ∃ (s : _) (a : I → _) (q : _), (∀ i, IsGood 𝔈 γ first ι₀ (μ₀.edge (a i)) (μ₀.edge s)) ∧ μ₀.mc s ≠ 0 ∧
      MC.measureRingMap (algebraMap Λ B) (μ₀.mc s) = μ.mc θ' * q ∧ μ.mc θ * q = ∑ i, algebraMap (𝕆 B) _ (algebraMap B _ (β i)) * MC.measureRingMap (algebraMap Λ B) (μ₀.mc (a i)) := by
  have hd := 𝒯.ℓ_eq
  obtain ⟨φ, oφ, hφ⟩ := μ₀.exists_map hd μ (algebraMap Λ B)
  obtain ⟨ψ, oψ, hψ⟩ := μ.exists_map hd μ₀ r
  obtain ⟨t2, sp⟩ := th.two (GreenLemma.ThickeningCoordinates.frames β) oφ oψ fun x => μ₀.mc_injective hd (by rw [(hψ _).1, (hφ _).1]; exact th.laurent.mapCoeff_mapCoeff_eq_self _)
  obtain ⟨n, q, hs⟩ := thick_dvd t2 θ'
  obtain ⟨a, ha⟩ := sp (θ * q)
  simp only [← μ.away_of, MC.𝕆.of_C] at ha
  have es : μ₀.edge (ψ θ' ^ n) = 𝒯.E.spec (MC.𝕆.map r) (μ.edge θ') ^ n := by rw [RingHom.map_pow, (hψ _).2]
  have good := h.good th.laurent (GreenLemma.ThickeningCoordinates.frames𝕆 β) pr γ van ord (n := n) (q := μ.edge q) (a := fun i => μ₀.edge (a i)) (by rw [← es, ← (hφ _).2, hs, μ.edge.map_mul])
    (by rw [← μ.edge.map_mul, ha, map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [μ.edge.map_mul, μ.edge_away hd, (hφ _).2])
  rw [← es] at good
  obtain ⟨i⟩ := β.index_nonempty
  refine ⟨_, a, μ.mc q, good, (map_ne_zero_iff _ (μ₀.mc_injective hd)).2 (ne_zero_of_map (good i).1), by rw [← (hφ _).1, hs, μ.mc.map_mul], ?_⟩
  rw [← μ.mc.map_mul, ha, map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [μ.mc.map_mul, μ.mc_away hd, (hφ _).1]

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.MeasureRatio.OverconvergentCoordinates
