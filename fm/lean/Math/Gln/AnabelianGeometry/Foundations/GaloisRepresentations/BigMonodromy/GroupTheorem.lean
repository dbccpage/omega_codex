import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.BigMonodromy.RankBound
noncomputable section
open Classical Matrix Filter Topology
namespace PadicSections.G.FunctionFieldLanglands.BigMonodromyGroup
open ComplexPowerSumRoots FrobeniusMeanData BaseChangeForAll MonodromyRankBound
theorem grp (h7 : CompactMatrixGroups.C7u) (h8 : CompactMatrixGroups.C8) (h9 : CompactMatrixGroups.C9) (hB : CompactMatrixGroups.BigG) {r : ℕ} [Fact r.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (N : Subgroup G) [hNn : N.Normal] (hN : IsClosed (N : Set G)) (Al : Subalgebra (PadicAlgCl r) (G → PadicAlgCl r))
    (hAl : ∀ f ∈ Al, Continuous f ∧ ∃ K : IntermediateField ℚ_[r] (PadicAlgCl r), FiniteDimensional ℚ_[r] K ∧ ∀ g, f g ∈ K)
    (hrk : ∀ (H : Subgroup G), IsOpen (H : Set G) → N ≤ H → ∀ δ ∈ Al, δ 1 = 1 → (∀ x ∈ H, ∀ y ∈ H, δ (x * y) = δ x * δ y) → (δ '' N).Finite)
    {n : ℕ} {d c : Fin n → ℕ} (hc : ∀ o, 1 ≤ c o) (Φ : (o : Fin n) → G →* Matrix (Fin (d o)) (Fin (d o)) (PadicAlgCl r)) (hΦ : ∀ o a b, (fun g => Φ o g a b) ∈ Al)
    (J : (o : Fin n) → Matrix (Fin (d o)) (Fin (d o)) (PadicAlgCl r)) (hJ : ∀ o, J o ^ c o = 1) (hJN : ∀ o, N ≤ CommutingStabilizer (Φ o) (J o)) (hJo : ∀ o, IsOpen (CommutingStabilizer (Φ o) (J o) : Set G))
    (F : G) (hF : ∀ o, ∃ ζ, IsPrimitiveRoot ζ (c o) ∧ CommutesUpToScalar (Φ o) (J o) F ζ) (b K M : ℕ) (hb : 12 ≤ b) (hK : 12 ≤ K) (hK' : ∀ o, (c o * b) ^ (2 * K) < K.factorial)
    (hs : ∀ (k : ℕ) (ω : Fin k → Fin n), IsSemisimpleRing (Algebra.adjoin (PadicAlgCl r) (LarsenMatrixCoefficients.wd Φ ω '' N)))
    (hr : ∀ k ≤ K, ∀ ω : Fin k → Fin n, Module.finrank (PadicAlgCl r) (SubgroupIntertwiners N (LarsenMatrixCoefficients.wd Φ ω) (LarsenMatrixCoefficients.wd Φ ω)) = cnt c ω) :
    ∃ (D : Fin n → ℕ) (U : Subgroup G), (∀ o, b < D o) ∧ IsOpen (U : Set G) ∧ ∀ g, (∀ o, ∃ ζ, IsPrimitiveRoot ζ (c o) ∧ CommutesUpToScalar (Φ o) (J o) g ζ) →
      ∃ h : Fin M → G, (∀ k, h k ∈ N) ∧ ∀ g' : Fin M → G, (∀ k, (h k * g)⁻¹ * g' k ∈ U) → ∃ α : (o : Fin n) → Fin M → Fin (D o) → (PadicAlgCl r)ˣ,
        (∀ o k m, 1 ≤ m → (Φ o (g' k ^ (c o * m))).trace = c o * ∑ a, (α o k a : PadicAlgCl r) ^ m) ∧
        ∀ u : (o : Fin n) → Fin M → Fin (D o) → ℤ, (∑ i, ∑ k, ∑ a, |u i k a|) ≤ b → u ≠ 0 → ¬ IsOfFinOrder (∏ i, ∏ k, ∏ a, α i k a ^ u i k a) := by
  have : CompactSpace N := isCompact_iff_compactSpace.1 hN.isCompact
  choose D P P' p1 p2 p3 p4 using fun o => blk (Φ o) (hc o) (hJ o)
  let ρ : (o : Fin n) → G → Matrix (Fin (D o)) (Fin (D o)) (PadicAlgCl r) := fun o g => P' o * Φ o g * P o
  have ρA : ∀ o a b, (fun g => ρ o g a b) ∈ Al := fun o => mul_mul_apply_mem_symmetricFunctionAlgebra Al (hΦ o) _ _
  have ρc : ∀ o, Continuous (ρ o) := fun o => continuous_matrix fun a b => (hAl _ (ρA o a b)).1
  have ρ1 : ∀ o, ρ o 1 = 1 := fun o => by simp [ρ, p1]
  have ρm : ∀ o, ∀ x, ∀ y ∈ CommutingStabilizer (Φ o) (J o), ρ o (x * y) = ρ o x * ρ o y := fun o x y hy => by
    simp only [ρ]
    rw [map_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ (Φ o y), (p3 o y hy).1]; simp only [Matrix.mul_assoc]
  have ρi : ∀ o, ∀ x ∈ CommutingStabilizer (Φ o) (J o), ρ o x * ρ o x⁻¹ = 1 := fun o x hx => by rw [← ρm o x _ (inv_mem hx), mul_inv_cancel, ρ1]
  obtain ⟨E₀, _, hE₀⟩ := common (fun (x : (o : Fin n) × Fin (D o) × Fin (D o)) g => ρ x.1 g x.2.1 x.2.2) fun x => (hAl _ (ρA _ _ _)).2
  have hD : ∀ o, b < D o := by
    intro o
    obtain ⟨ζ, h1, h2⟩ := hF o
    have h3 := p4 o F ζ h2 h1 0
    simp only [pow_zero, map_one, Matrix.mul_one, p1, trace_one, Fintype.card_fin] at h3
    have h4 : d o = c o * D o := by exact_mod_cast h3
    have h5 := (hK' o).trans_le (rank hc N Φ o (hr K le_rfl _))
    rw [h4] at h5
    exact lt_of_mul_lt_mul_left (lt_of_pow_lt_pow_left₀ _ (Nat.zero_le _) h5) (Nat.zero_le _)
  have hdet : ∀ o, ((fun g => (ρ o g).det) '' N).Finite := fun o => hrk _ (hJo o) (hJN o) _ (by
      have : (fun g => (ρ o g).det) = ∑ σ : Equiv.Perm (Fin (D o)), Equiv.Perm.sign σ • ∏ i, fun g => ρ o g (σ i) i := by
        ext g; simp [det_apply]
      rw [this]
      exact sum_mem fun σ _ => zsmul_mem (prod_mem fun i _ => ρA _ _ _) _) (by rw [ρ1, det_one]) fun x _ y hy => by rw [ρm o x y hy, det_mul]
  set A : Set G := {g | ∀ o, ∃ ζ, IsPrimitiveRoot ζ (c o) ∧ CommutesUpToScalar (Φ o) (J o) g ζ} with hA
  have hAc : ∀ g ∈ A, ∀ o, g ^ c o ∈ CommutingStabilizer (Φ o) (J o) := fun g hg o => by
    obtain ⟨ζ, h1, h2⟩ := hg o
    have := h2.pow (c o)
    rwa [h1.pow_eq_one] at this
  have hAcl : IsClosed A := by
    have : A = ⋂ o, ⋃ ζ ∈ primitiveRoots (c o) (PadicAlgCl r), {g | CommutesUpToScalar (Φ o) (J o) g ζ} := by
      ext g; simp [hA, mem_primitiveRoots (hc _)]
    rw [this]
    have hΦc : ∀ o, Continuous (Φ o) := fun o => continuous_matrix fun a b => (hAl _ (hΦ o a b)).1
    exact isClosed_iInter fun o => isClosed_biUnion_finset fun ζ _ => isClosed_eq ((hΦc o).matrix_mul continuous_const) ((continuous_const.matrix_mul (hΦc o)).const_smul ζ)
  have big : ∀ g ∈ A, ∀ Q : MvPolynomial ((o : Fin n) × Fin (D o) × Fin (D o)) (PadicAlgCl r),
      (∃ s : (i : Fin n) → Matrix (Fin (D i)) (Fin (D i)) (PadicAlgCl r), (∀ i, (s i).det = 1) ∧ MvPolynomial.eval (fun x => (s x.1 * ρ x.1 (g ^ c x.1)) x.2.1 x.2.2) Q ≠ 0) →
      ∃ h ∈ N, MvPolynomial.eval (fun x => ρ x.1 ((h * g) ^ c x.1) x.2.1 x.2.2) Q ≠ 0 := by
    intro g hg Q
    refine hB _ G N g n D c (fun o => CommutingStabilizer (Φ o) (J o)) ρ Q (fun o => ⟨hc o, hJN o, hAc g hg o, fun x _ y hy => ρm o x y hy⟩) fun Q hQ => ?_
    have cj : ∀ (m : ℕ) (h : N), g ^ m * h * (g ^ m)⁻¹ ∈ N := fun m h => hNn.conj_mem _ h.2 _
    let τ : (i : (o : Fin n) × Fin (c o)) → N →* Matrix (Fin (D i.1)) (Fin (D i.1)) (PadicAlgCl r) := fun i =>
      { toFun := fun h => ρ i.1 (g ^ (i.2 : ℕ) * h * (g ^ (i.2 : ℕ))⁻¹)
        map_one' := by simp [ρ1]
        map_mul' := fun x y => by rw [← ρm _ _ _ (hJN _ (cj _ y))]; simp [mul_assoc] }
    refine dens N Φ τ (fun o b => Φ o (g ^ (b : ℕ))⁻¹ * P o) (fun o b => P' o * Φ o (g ^ (b : ℕ))) (fun o b => ?_) (fun o b b' hbb => ?_) (fun o b h => ⟨?_, ?_⟩)
      (fun i => (ρc i.1).comp (by fun_prop)) ⟨E₀, inferInstance, fun i g a b => hE₀ ⟨i.1, a, b⟩ _⟩ (fun i => (hdet i.1).subset ?_) (fun o => hb.trans (hD o).le) hs
      (fun k hk => hr k (hk.trans hK)) Q fun h => hQ h h.2
    · rw [← Matrix.mul_assoc, Matrix.mul_assoc (P' o), ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one, p1]
    · obtain ⟨ζ, h1, h2⟩ := hg o
      have h0 := pow_ne_zero (b' : ℕ) (h1.ne_zero (Nat.ne_of_gt (hc o)))
      rw [← Matrix.mul_assoc, Matrix.mul_assoc (P' o), ← map_mul]
      refine p2 o _ _ ((h2.pow b).mul ((h2.pow b').inv h0)) fun e => hbb (Fin.ext (h1.pow_inj b.2 b'.2 ((mul_inv_eq_one₀ h0).1 e)))
    · show _ = (Φ o (g ^ (b : ℕ))⁻¹ * P o) * (P' o * Φ o (g ^ (b : ℕ) * h * (g ^ (b : ℕ))⁻¹) * P o)
      rw [Matrix.mul_assoc, ← (p3 o _ (hJN o (cj b h))).1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← map_mul, ← map_mul]; simp [mul_assoc]
    · show _ = (P' o * Φ o (g ^ (b : ℕ) * h * (g ^ (b : ℕ))⁻¹) * P o) * (P' o * Φ o (g ^ (b : ℕ)))
      rw [← Matrix.mul_assoc, ← (p3 o _ (hJN o (cj b h))).2, Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul, ← map_mul]; simp [mul_assoc]
    · rintro _ ⟨h, rfl⟩; exact ⟨_, cj _ h, rfl⟩
  obtain ⟨L, hL, hL'⟩ := h8 r (∏ o, ∏ _k : Fin M, ∏ _a : Fin (D o), Module.finrank ℚ_[r] E₀ * D o)
  let e := (Fintype.equivFin (Fin n × Fin M)).symm
  obtain ⟨Q, hQ1, hQ2⟩ := h7 (PadicAlgCl r) _ b L (fun j => D (e j).1) hL fun j => hD _
  let Ψ : (Fin M → (o : Fin n) → Matrix (Fin (D o)) (Fin (D o)) (PadicAlgCl r)) → Prop := fun y => MvPolynomial.eval (fun x => y (e x.1).2 (e x.1).1 x.2.1 x.2.2) Q ≠ 0
  obtain ⟨U, hU⟩ := h9 (Fin M → G) (Subgroup.pi Set.univ fun _ => N) {g' | Ψ fun k o => ρ o (g' k ^ c o)} ((fun g _ => g) '' A)
    (isOpen_ne_fun ((MvPolynomial.continuous_eval Q).comp (continuous_pi fun x => ((ρc _).comp (by fun_prop)).matrix_elem _ _)) continuous_const)
    (hAcl.isCompact.image (by fun_prop)).isClosed (by
      rintro _ ⟨g, hg, rfl⟩
      obtain ⟨s, s1, s2⟩ := hQ1 (fun j => ρ (e j).1 (g ^ c (e j).1)) fun j => (isUnit_det_of_right_inverse (ρi _ _ (hAc g hg _))).ne_zero
      obtain ⟨s, rfl⟩ := (Equiv.piCongrLeft (fun i : Fin n × Fin M => Matrix (Fin (D i.1)) (Fin (D i.1)) (PadicAlgCl r)) e).symm.surjective s
      have s1' : ∀ i, (s i).det = 1 := fun i => by obtain ⟨j, rfl⟩ := e.surjective i; exact s1 j
      obtain ⟨y, y1, y2⟩ := slots Ψ {y | ∃ s : (i : Fin n) → Matrix (Fin (D i)) (Fin (D i)) (PadicAlgCl r), (∀ i, (s i).det = 1) ∧ y = fun o => s o * ρ o (g ^ c o)}
        {y | ∃ h ∈ N, y = fun o => ρ o ((h * g) ^ c o)} (by
          rintro k y ⟨s, s1, hy⟩ h0
          let Q' : MvPolynomial ((o : Fin n) × Fin (D o) × Fin (D o)) (PadicAlgCl r) := MvPolynomial.bind₁
            (fun x => if (e x.1).2 = k then MvPolynomial.X ⟨(e x.1).1, x.2⟩ else MvPolynomial.C (y (e x.1).2 (e x.1).1 x.2.1 x.2.2)) Q
          have hq : ∀ y' : (o : Fin n) → Matrix (Fin (D o)) (Fin (D o)) (PadicAlgCl r), MvPolynomial.eval (fun x => y' x.1 x.2.1 x.2.2) Q' ≠ 0 ↔ Ψ (Function.update y k y') := by
            intro y'
            simp only [Ψ, Q', ← MvPolynomial.aeval_eq_eval, MvPolynomial.aeval_bind₁]
            refine iff_of_eq (congrArg (fun f => MvPolynomial.aeval f Q ≠ 0) (funext fun x => ?_))
            rw [Function.update_apply]
            split_ifs <;> simp
          obtain ⟨h, hh, h1⟩ := big g hg Q' ⟨s, s1, (hq fun o => s o * ρ o (g ^ c o)).2 (by rwa [← hy, Function.update_eq_self])⟩
          exact ⟨_, ⟨h, hh, rfl⟩, (hq fun o => ρ o ((h * g) ^ c o)).1 h1⟩)
        (fun k o => s (o, k) * ρ o (g ^ c o)) (fun k => ⟨fun o => s (o, k), fun o => s1' _, rfl⟩) s2
      choose h h1 h2 using y1
      exact ⟨h, fun k _ => h1 k, by rw [show y = _ from funext h2] at y2; exact y2⟩)
  refine ⟨D, (⨅ k, U.toSubgroup.comap (MonoidHom.mulSingle (fun _ => G) k)) ⊓ ⨅ o, CommutingStabilizer (Φ o) (J o), hD, ?_, fun g hg => ?_⟩
  · rw [Subgroup.coe_inf, Subgroup.coe_iInf, Subgroup.coe_iInf]
    exact (isOpen_iInter_of_finite fun k => U.isOpen.preimage (continuous_mulSingle k)).inter (isOpen_iInter_of_finite hJo)
  obtain ⟨h, h1, h2⟩ := hU _ ⟨g, hg, rfl⟩
  refine ⟨h, fun k => h1 k trivial, fun g' hg' => ?_⟩
  have hW := h2 (fun k => (h k * g)⁻¹ * g' k) (Subgroup.pi_mem_of_mulSingle_mem (H := U.toSubgroup) _ fun k => Subgroup.mem_iInf.1 (hg' k).1 k)
  rw [show (h * fun _ => g) * (fun k => (h k * g)⁻¹ * g' k) = g' from funext fun k => mul_inv_cancel_left _ _] at hW
  have hA' : ∀ k, g' k ∈ A := fun k o => by
    obtain ⟨ζ, z1, z2⟩ := hg o
    have := (CommutesUpToScalar.mul (hJN o (h1 k trivial)) z2).mul (Subgroup.mem_iInf.1 (hg' k).2 o)
    exact ⟨ζ, z1, by rwa [mul_inv_cancel_left, one_mul, mul_one] at this⟩
  choose α hα using fun o k => enum (ρi o _ (hAc _ (hA' k) o))
  refine ⟨α, fun o k m hm => ?_, fun u hu hu0 hf => hW (hQ2 (fun j => ρ (e j).1 (g' (e j).2 ^ c (e j).1)) (fun j => α _ (e j).2) (fun j => u _ (e j).2) (fun j => hα _ _) ?_ ?_ ?_)⟩
  · obtain ⟨ζ, z1, z2⟩ := hA' k o
    have : ∀ m, ρ o (g' k ^ (c o * m)) = ρ o (g' k ^ c o) ^ m := fun m => by
      induction m with
      | zero => simp [ρ1]
      | succ m ih => rw [mul_add, mul_one, pow_add, ρm _ _ _ (hAc _ (hA' k) o), ih, pow_succ]
    rw [p4 o _ ζ z2 z1]
    congr 1
    refine (congrArg trace (this m)).trans ?_
    rw [← CharpolyRootsOfBlocks.psum_eq _ m hm, hα, Multiset.map_map]; rfl
  · rwa [Equiv.sum_comp e fun i => ∑ a, |u i.1 i.2 a|, Fintype.sum_prod_type]
  · intro e0
    apply hu0
    ext o k a
    have : ∀ i : Fin n × Fin M, u i.1 i.2 = 0 := fun i => by obtain ⟨j, rfl⟩ := e.surjective i; exact congrFun e0 j
    exact congrFun (this (o, k)) a
  · rw [Equiv.prod_comp e fun i => ∏ a, α i.1 i.2 a ^ u i.1 i.2 a, Fintype.prod_prod_type]
    refine Units.ext ?_
    rw [Units.val_pow_eq_pow_val]
    refine hL' _ ((Units.coeHom _).isOfFinOrder hf) (LiesInExtensionOfDegreeLe.le ?_)
    simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val]
    exact LiesInExtensionOfDegreeLe.prod _ fun o => LiesInExtensionOfDegreeLe.prod _ fun k => LiesInExtensionOfDegreeLe.prod _ fun a => LiesInExtensionOfDegreeLe.root E₀ _ (fun x y => hE₀ ⟨o, x, y⟩ _) (by rw [hα]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ a)) _
end PadicSections.G.FunctionFieldLanglands.BigMonodromyGroup
