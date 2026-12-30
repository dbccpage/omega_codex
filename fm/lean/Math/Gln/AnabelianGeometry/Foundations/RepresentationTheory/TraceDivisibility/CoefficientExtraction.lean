import Gln.AnabelianGeometry.Foundations.RepresentationTheory.TraceDivisibility.GenericElement
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.TraceDivisibilityCharacters.KOfE
open KOfA KOfC
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
  {dg : (n : ℕ+) → G →* Multiplicative (ZMod n)} {χ : (PadicAlgCl p)ˣ → G →* (PadicAlgCl p)ˣ}

theorem point [CompactSpace G] (h1 : K1) (h3 : K3) (hχ : IsChi dg χ) {H : Set G} {κ ι : Type} [Fintype κ] [Fintype ι]
    (y : κ → (PadicAlgCl p)ˣ) (b : κ → PadicAlgCl p) (u : ι → (PadicAlgCl p)ˣ) (a : ι → PadicAlgCl p)
    (ny : ∀ k, ‖(y k).1‖ = 1) (nu : ∀ i, ‖(u i).1‖ = 1) (τ : ι → MatrixRepresentation₂ (PadicAlgCl p) G) (z : G) (n : ℕ) (hn : 1 ≤ n) (hz : HasProfiniteDegree dg z n)
    (hτ : ∀ i, (τ i).HasCoefficientsInSubalgebra (ContinuousCoefficientAlgebra p H) ∧ (τ i).2 z = 1)
    (hA : ∀ g : G, ∃ A : Multiset (PadicAlgCl p)ˣ, ∀ j, 1 ≤ j → (∑ k, b k * χ (y k) (g ^ j)) * (A.map fun x => x.1 ^ j).sum =
      ∑ i, a i * (χ (u i) (g ^ j) * (τ i).tr (g ^ j))) :
    ∃ d : ℕ+, ∀ (g : G) (s : ℕ), dg d g = Multiplicative.ofAdd (s : ZMod d) → ∃ m, ∀ j,
      ∑ i, a i * (u i).1 ^ (s + d * j) * (τ i).tr g = (∑ k, b k * (y k).1 ^ (s + d * j)) * ev m j := by
  let T := Finset.univ.image y ∪ Finset.univ.image u
  have hT : ∀ x ∈ T, ‖x.1‖ = 1 := by
    simp only [T, Finset.mem_union, Finset.mem_image]
    rintro _ (⟨k, -, rfl⟩ | ⟨k, -, rfl⟩)
    exacts [ny k, nu k]
  obtain ⟨d, hd, ht, hg⟩ := generic h1 hχ T hT z n hn hz
    {h | ∀ i v w, ((τ i).2 h).val v w = (1 : Matrix _ _ (PadicAlgCl p)) v w} (by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun v => isClosed_iInter fun w =>
        isClosed_eq ((hτ i).1 v w).1 continuous_const) fun k i v w => by simp [(hτ i).2]
  lift d to ℕ+ using hd
  refine ⟨d, fun g s hs => ?_⟩
  choose nn la hla using fun i => (τ i).eig g
  let ε := (Fintype.equivFin (Σ i, Fin (nn i))).symm
  obtain ⟨h, hW, hh⟩ := hg g _ (Set.finite_range fun t => la (ε t).1 (ε t).2)
  have hW' : ∀ i j, (τ i).tr ((g * h) ^ j) = ∑ k, (la i k).1 ^ j := fun i j => by
    have : (τ i).2 h = 1 := Units.ext (Matrix.ext (hW i))
    rw [← hla]; simp [MatrixRepresentation₂.tr, this]
  obtain ⟨A, hA⟩ := hA (g * h)
  let φ : Subgroup.closure (T : Set (PadicAlgCl p)ˣ) →* (PadicAlgCl p)ˣ :=
    { toFun := fun x => χ x (g * h)
      map_one' := hχ.one _
      map_mul' := fun x x' => hχ.mul _ _ (nrm T hT x) (nrm T hT x') _ }
  let y' : κ → Subgroup.closure (T : Set (PadicAlgCl p)ˣ) := fun k => ⟨y k, Subgroup.subset_closure (by simp [T])⟩
  let u' : ι → Subgroup.closure (T : Set (PadicAlgCl p)ˣ) := fun k => ⟨u k, Subgroup.subset_closure (by simp [T])⟩
  have sL := fun θ => KOfF.finsupp_sum_single_mul Finset.univ y' b (RingHom.id _) θ
  simp only [RingHom.id_apply] at sL
  have sR : ∀ (θ : _ → PadicAlgCl p) (j : ℕ), ∑ t, (la (ε t).1 (ε t).2).1 ^ j *
      ((Finsupp.single (u' (ε t).1) (a (ε t).1)).sum fun x c => c * θ x) = ∑ i, a i * θ (u' i) * ∑ k, (la i k).1 ^ j := fun θ j => by
    rw [ε.sum_comp fun t => (la t.1 t.2).1 ^ j * ((Finsupp.single (u' t.1) (a t.1)).sum fun x c => c * θ x), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [← Finset.sum_mul, mul_comm (a i * _)]
  obtain ⟨m, hm⟩ := h3 _ _ φ s d _ (∑ k, Finsupp.single (y' k) (b k)) (fun t => Finsupp.single (u' (ε t).1) (a (ε t).1))
    (fun t => la (ε t).1 (ε t).2) A ⟨T, rfl⟩ d.pos (fun x hx => ⟨ht x hx, by
      change χ x (g * h) = _
      rw [map_mul, (hh x).1 hx, mul_one]
      exact hχ.tor _ (nrm T hT x) g d s (congrArg Subtype.val (ht x hx)) hs⟩) (fun x => (hh x).2) (fun j hj => by
      rw [sL, sR]
      have := hA j hj
      simp only [hW', map_pow, Units.val_pow_eq_pow_val, ← mul_assoc] at this
      simp only [Multiset.pure_def, Multiset.bind_def, Multiset.bind_singleton, Multiset.map_map, Function.comp_def]
      exact this)
  refine ⟨m, fun j => ?_⟩
  have := hm j
  have e := sR (fun x => x.1.1 ^ (s + d * j)) 1
  simp only [← hla] at e
  simp only [pow_one] at e
  rw [sL, e] at this
  exact this

theorem extract {K X : Type} [Field K] {N : ℕ} (C : X → Prop) (f : Fin N → X → K) (al : Fin N → ℕ → K) (be : ℕ → K)
    (h : ∀ x, C x → ∃ m, ∀ j, ∑ q, al q j * f q x = be j * ev m j) (q : Fin N)
    (hq : ∀ t : Fin N → K, (∀ x, C x → ∑ i, t i * f i x = 0) → t q = 0) : ∃ m, ∀ j, al q j = be j * ev m j := by
  have ev' : ∀ (m : Kˣ →₀ K) j, ev m j = Finsupp.linearCombination K (fun x : Kˣ => x.1 ^ j) m := fun _ _ => rfl
  let V : Submodule K (Fin N → K) :=
    { carrier := {v | ∃ m, ∀ j, ∑ q, al q j * v q = be j * ev m j}
      zero_mem' := ⟨0, by simp [ev']⟩
      add_mem' := fun ⟨m, hm⟩ ⟨m', hm'⟩ => ⟨m + m', fun j => by
        simp [mul_add, Finset.sum_add_distrib, hm, hm', ev']⟩
      smul_mem' := fun c v ⟨m, hm⟩ => ⟨c • m, fun j => by
        rw [ev', map_smul, ← ev', smul_eq_mul, mul_left_comm, ← hm, Finset.mul_sum]
        simp [mul_left_comm]⟩ }
  have : (fun i => if q = i then (1 : K) else 0) ∈ V := by
    by_contra hc
    obtain ⟨l, l1, l2⟩ := V.exists_dual_map_eq_bot_of_notMem hc inferInstance
    refine l1 (hq (fun i => l fun j => if i = j then 1 else 0) fun x hx => ?_)
    have : l (fun i => f i x) ∈ V.map l := Submodule.mem_map_of_mem (h x hx)
    rw [l2, Submodule.mem_bot, LinearMap.pi_apply_eq_sum_univ] at this
    simpa [mul_comm] using this
  obtain ⟨m, hm⟩ := this
  exact ⟨m, by simpa using hm⟩
end PadicSections.G.FunctionFieldLanglands.TraceDivisibilityCharacters.KOfE
