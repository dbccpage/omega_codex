import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.CompletionDefs
set_option autoImplicit false
open IsLocalRing Matrix Polynomial

namespace ArtinGaloisProofs.PolarisedExtension

theorem comm_scalar {H n S : Type} [Group H] [Fintype n] [DecidableEq n] [Nonempty n] [CommRing S]
    [IsLocalRing S] (h10 : ArtinGalois.ReciprocityTheoremAssembly.R10_2) (r : H →* Matrix n n S) (hr : ArtinGalois.ReciprocityTheoremAssembly.Spans r)
    (y : Matrix n n S) (hy : ∀ g, y * r g = r g * y) : ∃ a : S, y = a • (1 : Matrix n n S) := by
  obtain ⟨x, -, hu⟩ := h10 H n S r r hr hr (fun _ => rfl)
  obtain ⟨a, rfl⟩ := hu y hy
  obtain ⟨b, hb⟩ := hu 1 (fun g => by simp)
  obtain ⟨i⟩ := ‹Nonempty n›
  have h1 : b * x.val i i = 1 := by
    have := congrFun (congrFun hb i) i
    simpa [eq_comm] using this
  have hbu : IsUnit b := isUnit_iff_exists_inv.2 ⟨_, h1⟩
  refine ⟨a * ((hbu.unit⁻¹ : Sˣ) : S), ?_⟩
  have hx : x.val = ((hbu.unit⁻¹ : Sˣ) : S) • (1 : Matrix n n S) := by
    rw [hb, smul_smul]
    have : ((hbu.unit⁻¹ : Sˣ) : S) * b = 1 := hbu.val_inv_mul
    rw [this, one_smul]
  rw [hx, smul_smul]

theorem spans_of_trace {H n S : Type} [Group H] [Fintype n] [DecidableEq n] [CommRing S]
    (r s : H →* Matrix n n S) (hr : ArtinGalois.ReciprocityTheoremAssembly.Spans r) (hts : ∀ g, (s g).trace = (r g).trace) :
    ArtinGalois.ReciprocityTheoremAssembly.Spans s := by
  have hE : ∀ i j : n, ∃ c : H →₀ S, (c.sum fun h a => a • r h) = single i j 1 := fun i j => by
    have : single i j (1 : S) ∈ Submodule.span S (Set.range r) := hr ▸ Submodule.mem_top
    exact Finsupp.mem_span_range_iff_exists_finsupp.1 this
  choose c hc using hE
  have key : ∀ d e : H →₀ S, ((d.sum fun h a => a • s h) * (e.sum fun h a => a • s h)).trace
      = ((d.sum fun h a => a • r h) * (e.sum fun h a => a • r h)).trace := by
    intro d e
    simp only [Finsupp.sum, Finset.sum_mul, Finset.mul_sum, trace_sum, Matrix.smul_mul,
      Matrix.mul_smul, trace_smul, ← map_mul, hts]
  let u : n → n → Matrix n n S := fun i j => (c i j).sum fun h a => a • s h
  have hu : ∀ i j l k, (u i j * u l k).trace = if l = j ∧ k = i then 1 else 0 := by
    intro i j l k
    simp only [u]
    rw [key, hc, hc, trace_single_mul, single_apply]
    simp
  let ψ : Matrix n n S →ₗ[S] Matrix n n S :=
    { toFun := fun y => Matrix.of fun k l => (y * u l k).trace
      map_add' := by intro a b; ext k l; simp [Matrix.add_mul, trace_add]
      map_smul' := by intro a b; ext k l; simp [trace_smul] }
  let φ : Matrix n n S → Matrix n n S := fun z => ∑ i, ∑ j, z i j • u i j
  have hψφ : ∀ z, ψ (φ z) = z := by
    intro z; ext k l
    simp only [ψ, φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Finset.sum_mul, trace_sum,
      Matrix.smul_mul, trace_smul, hu, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp [ite_and]
  have hinj := OrzechProperty.injective_of_surjective_endomorphism ψ (fun z => ⟨φ z, hψφ z⟩)
  rw [ArtinGalois.ReciprocityTheoremAssembly.Spans, eq_top_iff]
  intro y _
  have hy : y = φ (ψ y) := hinj (by rw [hψφ])
  rw [hy]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  exact Finsupp.mem_span_range_iff_exists_finsupp.2 ⟨c i j, rfl⟩

theorem spans_red {H n R : Type} [Group H] [Fintype n] [DecidableEq n] [CommRing R] [IsLocalRing R]
    (r : H →* Matrix n n R) (V : H →* Matrix n n (ResidueField R))
    (hV : ∀ h, (r h).map (residue R) = V h) (hr : ArtinGalois.ReciprocityTheoremAssembly.Spans r) : ArtinGalois.ReciprocityTheoremAssembly.Spans V := by
  rw [ArtinGalois.ReciprocityTheoremAssembly.Spans, eq_top_iff]
  intro y _hy
  clear _hy
  obtain ⟨y', rfl⟩ : ∃ y' : Matrix n n R, y'.map (residue R) = y :=
    ⟨y.map (Function.surjInv residue_surjective), by
      ext i j; simp [Function.surjInv_eq residue_surjective]⟩
  have hy' : y' ∈ Submodule.span R (Set.range r) := hr ▸ Submodule.mem_top
  induction hy' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h, rfl⟩ := hx
    rw [hV]; exact Submodule.subset_span ⟨h, rfl⟩
  | zero => simp
  | add x z _ _ hx hz =>
    have : (x + z).map (residue R) = x.map (residue R) + z.map (residue R) := by
      ext i j; simp
    rw [this]; exact add_mem hx hz
  | smul a x _ hx =>
    have : (a • x).map (residue R) = residue R a • x.map (residue R) := by
      ext i j; simp
    rw [this]; exact Submodule.smul_mem _ _ hx

theorem exists_unit_trace {H n S : Type} [Group H] [Fintype n] [DecidableEq n] [Nonempty n]
    [CommRing S] [IsLocalRing S] (r : H →* Matrix n n S) (hr : ArtinGalois.ReciprocityTheoremAssembly.Spans r)
    (A B : Matrix n n S) (hAB : A * B = 1) : ∃ h, IsUnit (A * r h).trace := by
  by_contra hne
  push_neg at hne
  have hall : ∀ y ∈ Submodule.span S (Set.range r), (A * y).trace ∈ maximalIdeal S := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h, rfl⟩ := hx
      exact (mem_maximalIdeal _).2 (hne h)
    | zero => simp
    | add x z _ _ hx hz => rw [Matrix.mul_add, trace_add]; exact add_mem hx hz
    | smul a x _ hx =>
      rw [Matrix.mul_smul, trace_smul, smul_eq_mul]; exact Ideal.mul_mem_left _ _ hx
  obtain ⟨i⟩ := ‹Nonempty n›
  have := hall (B * single i i 1) (hr ▸ Submodule.mem_top)
  rw [← Matrix.mul_assoc, hAB, Matrix.one_mul, trace_single_eq_same] at this
  exact (maximalIdeal.isMaximal S).ne_top ((Ideal.eq_top_iff_one _).2 this)

theorem eq_one_of_sq {R : Type} [CommRing R] [IsLocalRing R] (h2 : IsUnit (2 : R)) (b : R)
    (hb : residue R b = 1) (hsq : b * b = 1) : b = 1 := by
  have h1 : IsUnit (b + 1) := by
    have h2' : residue R 2 ≠ 0 := (residue_ne_zero_iff_isUnit (2 : R)).2 h2
    rw [map_ofNat] at h2'
    rw [← residue_ne_zero_iff_isUnit, map_add, hb, map_one, one_add_one_eq_two]
    exact h2'
  have h0 : (b - 1) * (b + 1) = 0 := by linear_combination hsq
  exact sub_eq_zero.1 ((h1.mul_left_eq_zero).1 h0)

theorem exists_sqrt {R : Type} [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    (h2 : IsUnit (2 : R)) (ν : R) (hν : residue R ν = 1) :
    ∃ μ : R, μ * μ * ν = 1 ∧ residue R μ = 1 := by
  have hνu : IsUnit ν := (residue_ne_zero_iff_isUnit ν).1 (by rw [hν]; exact one_ne_zero)
  set w : R := ((hνu.unit⁻¹ : Rˣ) : R) with hw
  have hwν : w * ν = 1 := hνu.val_inv_mul
  have hwr : residue R w = 1 := by
    have := congrArg (residue R) hwν
    rwa [map_mul, hν, mul_one, map_one] at this
  obtain ⟨μ, hroot, hμ⟩ := HenselianRing.is_henselian (R := R) (I := maximalIdeal R)
    (X ^ 2 - C w) (monic_X_pow_sub_C w (by norm_num)) 1
    (by
      rw [← residue_eq_zero_iff]
      simp [hwr])
    (by
      simpa [one_add_one_eq_two] using h2.map (Ideal.Quotient.mk (maximalIdeal R)))
  refine ⟨μ, ?_, ?_⟩
  · have := hroot.eq_zero
    simp only [eval_sub, eval_pow, eval_X, eval_C] at this
    linear_combination ν * this + hwν
  · rw [← sub_eq_zero, ← map_one (residue R), ← map_sub, residue_eq_zero_iff]
    exact hμ

end ArtinGaloisProofs.PolarisedExtension
