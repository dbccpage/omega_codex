import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ArtinianLifting.SetLift
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ArtinianLifting.Kernel
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LiftOfKilledObstruction
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det ArtinAllFields.Gal.Pres ArtinSoluble ArtinSoluble.CA DiscreteCohomology Dual Filter IsLocalRing TensorProduct ArtinAllFieldsProofs.BasePointObstruction

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n : ℕ} {𝔶 : Ideal (𝒰 O D.K n)}

theorem set_lift_inv (S : D.K.Lev) (C : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] (N : Ideal C)
    (P : Sol D.K n (C ⧸ N)) (hP : IsSol S P) (t : Fin n → C) (ht : ∀ j, Ideal.Quotient.mk N (t j) = P.t j) :
    ∃ x₀ : D.K.G → El n C, IsLocallyConstant x₀ ∧ x₀ 1 = 1 ∧ (∀ a ∈ inertiaOff D.K.G S.set, x₀ a = 1) ∧
      (∀ a, (x₀ a).map (Ideal.Quotient.mk N) = P.x a) ∧
      (∀ a b, (groupLaw₂ t (x₀ a) (x₀ b)).map (Ideal.Quotient.mk N) = (x₀ (a * b)).map (Ideal.Quotient.mk N)) ∧
      ∀ a, ∀ j ∈ inertiaOff D.K.G S.set, x₀ (a * j) = x₀ a := by
  obtain ⟨x₀, h1, h2, h3, h4, h5, h6⟩ := set_lift S C N P hP t ht
  exact ⟨x₀, h1, h2, h3, h5, h6, h4⟩

theorem resid_of_map_quotient_eq {R₀ : Type} [CommRing R₀] (φ : R₀ →+* 𝒰 O D.K n ⧸ 𝔶) (X : D.K.G →* MatrixVectorAlgebra n R₀)
    (hX : ∀ g, (X g).map φ = MatrixVectorAlgebra.mk ((xbar 𝔶).x g).y fun j => ((xbar 𝔶).x g).e j * tail j ((xbar 𝔶).x g⁻¹).y)
    (S₀ : D.K.Lev) (hS₀ : core O n D S₀ ≤ 𝔶)
    (C : Type) [CommRing C] [Algebra O C] [IsCNL C] (N : Ideal C) (g : 𝒰 O D.K n →ₐ[O] C) [IsLocalHom g]
    (hN : N * N = ⊥) (h𝔶 : ∀ y ∈ 𝔶, ∀ z ∈ N, g y * z = 0)
    [Module R₀ N] (hact : ∀ (r : R₀) (u : 𝒰 O D.K n) (z : N), φ r = Ideal.Quotient.mk 𝔶 u → ((r • z : N) : C) = g u * z)
    (x₀ : D.K.G → El n C) (hmod : ∀ a, (x₀ a).map (Ideal.Quotient.mk N) = (((uS O D.K n).map g).x a).map (Ideal.Quotient.mk N))
    (a : D.K.G) : Resid N (x₀ a) (X a) := by
  intro z
  have hJ : ∀ b ∈ N, ∀ w ∈ N, b * w = 0 := fun b hb w hw => by
    have := Ideal.mul_mem_mul hb hw
    rwa [hN, Ideal.mem_bot] at this
  have hm : x₀ a - ((uS O D.K n).map g).x a ∈ el N := by
    have := (sub_ker (Ideal.Quotient.mk N)).2 (hmod a)
    rwa [Ideal.mk_ker] at this
  have key : ∀ (c : C) (u : 𝒰 O D.K n), c - g u ∈ N → c * z = g u * z := fun c u h => by
    have := hJ _ h _ z.2
    rwa [sub_mul, sub_eq_zero] at this
  have tmap : ∀ (M : Mat n R₀) (j : Fin n), tail j (M.map φ) = φ (tail j M) := fun M j => by
    simp [tail, map_prod]
  have tmap' : ∀ (M : Mat n (𝒰 O D.K n)) (j : Fin n), tail j (M.map (Ideal.Quotient.mk 𝔶)) = Ideal.Quotient.mk 𝔶 (tail j M) :=
    fun M j => by simp [tail, map_prod]
  refine ⟨fun i k => ?_, fun j => ?_⟩
  · have hφ : φ ((X a).y i k) = Ideal.Quotient.mk 𝔶 (((uS O D.K n).x a).y i k) := by
      have := congrArg (fun L => L.y i k) (hX a)
      simpa [Sol.map, El.map] using this
    rw [hact _ _ z hφ]
    apply key
    have := hm.1 i k
    simpa [Sol.map, El.map] using this
  · have htail : ∀ b, φ (tail j (X b).y) = Ideal.Quotient.mk 𝔶 (tail j ((uS O D.K n).x b).y) := fun b => by
      have := congrArg (fun L => tail j L.y) (hX b)
      simp only [MatrixVectorAlgebra.map_y, MatrixVectorAlgebra.mk_y] at this
      rw [← tmap, this, ← tmap']
      rfl
    set T := tail j ((uS O D.K n).x a⁻¹).y * tail j ((uS O D.K n).x a).y with hT
    have hT1 : T - 1 ∈ 𝔶 := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]
      have h1 : tail j (X a⁻¹).y * tail j (X a).y = 1 := by
        rw [← tail_mul, ← MatrixVectorAlgebra.mul_y, ← map_mul, inv_mul_cancel, map_one, MatrixVectorAlgebra.one_y, tail_one]
      rw [hT, map_mul, ← htail, ← htail, ← map_mul, h1, map_one]
    have hφ : φ ((toEl (X a)).e j) = Ideal.Quotient.mk 𝔶 (((uS O D.K n).x a).e j * T) := by
      have hu := congrArg (fun L => L.u j) (hX a)
      simp only [MatrixVectorAlgebra.map_u, MatrixVectorAlgebra.mk_u] at hu
      rw [toEl_e, map_mul, hu, hT, ← mul_assoc, map_mul, map_mul, htail a]
      rw [show ((xbar 𝔶).x a).e j = Ideal.Quotient.mk 𝔶 (((uS O D.K n).x a).e j) from rfl,
        show tail j ((xbar 𝔶).x a⁻¹).y = Ideal.Quotient.mk 𝔶 (tail j ((uS O D.K n).x a⁻¹).y) from tmap' _ j]
    rw [hact _ _ z hφ, map_mul, mul_assoc]
    have hgT : g T * (z : C) = z := by
      have := h𝔶 _ hT1 _ z.2
      rwa [map_sub, map_one, sub_mul, one_mul, sub_eq_zero] at this
    rw [hgT]
    apply key
    have := hm.2 j
    simpa [Sol.map, El.map] using this

theorem res_triv (C : Type) [CommRing C] [Algebra O C] [IsCNL C] (g : 𝒰 O D.K n →ₐ[O] C) [IsLocalHom g] (a : D.K.G) :
    ((uS O D.K n).map g).x a - 1 ∈ el (maximalIdeal C) := by
  have hX : ∀ c, g (Ser.X O c) ∈ maximalIdeal C := fun c u => Ser.X_mem (O := O) c (u.of_map g _)
  refine ⟨fun i k => ?_, fun j => ?_⟩
  · simp only [uS, Sol.map, Sol.of, ElementCoordinate.of, El.map, sub_y, El.one_y, Matrix.sub_apply, Matrix.map_apply, Matrix.add_apply,
      Matrix.of_apply, map_add, Matrix.one_apply]
    split_ifs <;> simpa using hX _
  · simp only [uS, Sol.map, Sol.of, ElementCoordinate.of, El.map, sub_e, Pi.sub_apply, Function.comp_apply]
    simpa using hX _

theorem res_triv_of_mod {C : Type} [CommRing C] [IsLocalRing C] (N : Ideal C) (hN : N ≠ ⊤) (g h : El n C)
    (hgh : g.map (Ideal.Quotient.mk N) = h.map (Ideal.Quotient.mk N)) (hh : h - 1 ∈ el (maximalIdeal C)) :
    g - 1 ∈ el (maximalIdeal C) := by
  have h1 : g - h ∈ el N := by
    have := (sub_ker (Ideal.Quotient.mk N)).2 hgh
    rwa [Ideal.mk_ker] at this
  have h2 := add_mem (idealElements_mono (le_maximalIdeal hN) h1) hh
  rwa [sub_add_sub_cancel] at h2

theorem tail_unit {C : Type} [CommRing C] [IsLocalRing C] (g : El n C) (hg : g - 1 ∈ el (maximalIdeal C)) (j : Fin n) :
    IsUnit (tail j g.y) := by
  have hd : ∀ i : Fin (n + 1), IsUnit (g.y i i) := fun i => by
    have hi : g.y i i - 1 ∈ maximalIdeal C := by
      have := hg.1 i i
      simpa using this
    by_contra hx
    have hx' : g.y i i ∈ maximalIdeal C := hx
    have h1 : (1 : C) ∈ maximalIdeal C := by
      have := sub_mem hx' hi
      rwa [sub_sub_cancel] at this
    exact (maximalIdeal.isMaximal C).ne_top ((Ideal.eq_top_iff_one _).2 h1)
  unfold tail
  exact IsUnit.prod_iff.mpr fun i _ => hd i

theorem tail_unit_X {R₀ : Type} [CommRing R₀] (X : D.K.G →* MatrixVectorAlgebra n R₀) (a : D.K.G) (j : Fin n) : IsUnit (tail j (X a).y) := by
  have h := tail_mul j (X a).y (X a⁻¹).y
  rw [← MatrixVectorAlgebra.mul_y, ← map_mul, mul_inv_cancel, map_one, MatrixVectorAlgebra.one_y, tail_one] at h
  exact IsUnit.of_mul_eq_one _ h.symm

theorem inertia_conj (S : D.K.Lev) : ∀ w ∉ S.set, ∀ j : D.K.G, (j : 𝔾 p) ∈ w.I → ∀ a : D.K.G,
    a⁻¹ * j * a ∈ inertiaOff D.K.G S.set := by
  intro w hw j hj a
  refine ⟨(a : 𝔾 p)⁻¹ • w, fun h => hw ?_, ?_⟩
  · have := S.isLevel.stable (a : 𝔾 p) a.2 _ h
    simpa using this
  · rw [Place.mem_I_smul]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, inv_inv]
    convert hj using 1
    group

theorem mem_primes (S : D.K.Lev) : ∀ w ∈ S.set, D.K.prime w ∈ S.primes := by
  intro w hw
  rw [Fld.Lev.mem_primes, ← D.K.mover_smul w]
  exact S.isLevel.stable _ (D.K.mover_mem w) _ hw

theorem ne_top {C : Type} [CommRing C] [IsLocalRing C] (N : Ideal C) (hN : N * N = ⊥) : N ≠ ⊤ := by
  intro h
  have h1 : (1 : C) ∈ N * N := by rw [h, Ideal.top_mul]; trivial
  rw [hN] at h1
  exact one_ne_zero ((Ideal.mem_bot).1 h1)

theorem p_mem (C : Type) [CommRing C] [Algebra O C] [IsCNL C] (g : 𝒰 O D.K n →ₐ[O] C) [IsLocalHom g] :
    (p : C) ∈ maximalIdeal C := by
  intro u
  have h1 : (p : 𝒰 O D.K n) ∈ maximalIdeal (𝒰 O D.K n) :=
    Ser.mem_max_iff.2 (by rw [map_natCast]; exact IsScal.p_mem)
  rw [← map_natCast g p] at u
  exact h1 (u.of_map g _)

end ArtinAllFieldsProofs.LiftOfKilledObstruction
