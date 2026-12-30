import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.ConstantAutomorphismStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.GroupGenus
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.ConjugationByMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.OpenSubgroupFixedField.InertiaConjugation

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open IntermediateField Module Filter AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal TensorProduct
open AbsoluteGrothendieck.L0 (Qb chi)
theorem isField_centralizer_of_irreducible {K C V G : Type} [Field K] [Field C] [Algebra K C] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (g : G →* End K V) (S : G →* End K C) (d : G) (θ : C) (t : C ⊗[K] V) (L : C ⊗[K] V → Prop) (hL : ∀ x, L x ↔ (∀ᶠ γ in nhds 1, map (S γ) (g γ) x = x) ∧ (g d).baseChange C x = θ • x)
    (t0 : t ≠ 0) (l : L t) (ln : ∀ x, L x → ∃ c : C, x = c • t) (hS : ∀ γ c, S γ (θ * c) = θ * S γ c) (cm : ∀ γ, Commute (g γ) (g d))
    (si : ∀ W : Submodule K V, (∀ γ, ∀ x ∈ W, g γ x ∈ W) → W = ⊥ ∨ W = ⊤) (U : Subgroup G) (hU : (U : Set G) ∈ nhds 1) : IsField (Subalgebra.centralizer K (g '' insert d U)) := by
  have mb : ∀ (s : End K C) (a f : End K V) x, map s a (f.baseChange C x) = map s (a * f) x ∧ f.baseChange C (map s a x) = map s (f * a) x := fun s a f x => by
    induction x <;> simp_all
  have mm : ∀ γ δ x, map (S γ) (g γ) (map (S δ) (g δ) x) = map (S (γ * δ)) (g (γ * δ)) x := fun γ δ x => by induction x <;> simp_all
  have lγ : ∀ γ, L (map (S γ) (g γ) t) := fun γ => (hL _).2 ⟨by
    filter_upwards [(show Continuous fun δ => γ⁻¹ * δ * γ by fun_prop).tendsto' 1 1 (by simp) ((hL t).1 l).1] with δ h
    rw [mm, show δ * γ = γ * (γ⁻¹ * δ * γ) by group, ← mm]
    exact congrArg _ h, by
    rw [(mb _ _ _ _).2, ← (cm γ).eq, ← (mb _ _ _ _).1, ((hL t).1 l).2]
    generalize t = x
    induction x <;> simp_all [smul_tmul']⟩
  have z : ∀ f : End K V, f.baseChange C t = 0 → f = 0 := fun f h => by
    obtain e | e := si (⨅ γ, (f * g γ).ker) fun γ x m => (Submodule.mem_iInf _).2 fun δ => by simpa using (Submodule.mem_iInf _).1 m (δ * γ)
    · refine (t0 ?_).elim
      let b := Basis.ofVectorSpace K C
      classical
      refine (equivFinsuppOfBasisLeft b).map_eq_zero_iff.1 (Finsupp.ext fun i => (Submodule.mem_bot K).1 (e ▸ (Submodule.mem_iInf _).2 fun γ => ?_))
      obtain ⟨c, q⟩ := ln _ (lγ γ)
      have := congrArg (fun x => map (S γ⁻¹) (1 : End K V) (f.baseChange C x)) q
      simp only [map_smul, h, smul_zero, map_zero, (mb _ _ _ _).2] at this
      have w : ∀ x, equivFinsuppOfBasisLeft b (map (S γ⁻¹) (1 : End K V) (map (S γ) (f * g γ) x)) i = (f * g γ) (equivFinsuppOfBasisLeft b x i) := fun x => by
        induction x with
        | zero => simp
        | tmul c v => simp [← End.mul_apply (S γ⁻¹), ← map_mul]
        | add x y a b => simp only [map_add, Finsupp.add_apply, a, b]
      rw [LinearMap.mem_ker, ← w, this]; simp
    · exact LinearMap.ext fun x => by
        have := (Submodule.mem_iInf _).1 (e ▸ Submodule.mem_top (x := x)) 1
        rwa [map_one, mul_one] at this
  choose c hc using fun f : Subalgebra.centralizer K (g '' insert d U) => ln (f.1.baseChange C t) ((hL _).2 ⟨by
    filter_upwards [((hL t).1 l).1, hU] with γ h m
    rw [(mb _ _ _ _).1, f.2 _ ⟨γ, .inr m, rfl⟩, ← (mb _ _ _ _).2, h], by
    rw [← End.mul_apply, ← LinearMap.baseChange_mul, f.2 _ ⟨d, .inl rfl, rfl⟩, LinearMap.baseChange_mul, End.mul_apply, ((hL t).1 l).2, map_smul]⟩)
  have mu : ∀ f f', (f.1 * f'.1).baseChange C t = (c f' * c f) • t := fun f f' => by rw [LinearMap.baseChange_mul, End.mul_apply, hc, map_smul, hc, smul_smul]
  have c0 : ∀ f, c f = 0 → f = 0 := fun f h => Subtype.ext (z _ (by rw [hc, h, zero_smul]))
  refine ⟨⟨1, 0, fun h => t0 (by simpa using congrArg (fun f => f.1.baseChange C t) h)⟩, fun f f' => Subtype.ext (sub_eq_zero.1 (z _ ?_)), fun {f} n => ?_⟩
  · rw [LinearMap.baseChange_sub, LinearMap.sub_apply]
    exact sub_eq_zero.2 ((mu f f').trans (mul_comm (c f) _ ▸ (mu f' f).symm))
  · refine LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero (LinearMap.mulLeft K f)).2 fun a h => c0 a ?_) 1
    have := mu f a
    rw [show f.1 * a.1 = 0 from congrArg Subtype.val h, LinearMap.baseChange_zero, LinearMap.zero_apply, eq_comm, smul_eq_zero, mul_eq_zero] at this
    exact (this.resolve_right t0).resolve_right (mt (c0 f) n)
section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {k : IntermediateField ℚ_[p] (Qb p)} {u y : F} {π : GaloisGroupOverLine k u →* padicAbsGaloisGroup p} {d : GaloisGroupOverLine k u} {m : ℕ} (h : IsCyclicCoveringOfLine y π d m)
include h
theorem galois_apply_mem_adjoin_pair (γ : GaloisGroupOverLine k u) {z} (i : z ∈ (Qb p)⟮u, y⟯) : γ z ∈ (Qb p)⟮u, y⟯ := by
  obtain ⟨-, -, -, c, -, y0, n, ζ, q, -⟩ := h
  induction i using adjoin_induction with
  | mem x e =>
    obtain rfl | rfl := e
    · exact (γ.commutes ⟨x, mem_adjoin_simple_self _ _⟩).symm ▸ subset_adjoin _ _ (.inl rfl)
    have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    obtain ⟨i, -, e⟩ := (q.map_of_injective (algebraMap k F).injective).eq_pow_of_pow_eq_one (ξ := γ x / x) (by
      rw [div_pow, ← map_pow, show γ (x ^ _) = x ^ _ from γ.commutes ⟨_, n⟩]; exact div_self (pow_ne_zero _ y0))
    rw [← (eq_div_iff y0).1 e]
    exact mul_mem (pow_mem (IntermediateField.algebraMap_mem _ ζ.1) _) (subset_adjoin _ _ (.inr rfl))
  | algebraMap x => exact c γ x ▸ IntermediateField.algebraMap_mem _ _
  | add x z _ _ a b => exact map_add γ x z ▸ add_mem a b
  | inv x _ a => exact map_inv₀ γ x ▸ inv_mem a
  | mul x z _ _ a b => exact map_mul γ x z ▸ mul_mem a b
theorem transport_unique₂ (γ : GaloisGroupOverLine k u) {R : Type} {l l' l'' : Ge (Qb p)⟮u, y⟯ → R} (a : CarriesFunctionTo γ l l') (b : CarriesFunctionTo γ l l'') : l' = l'' := funext fun v =>
  have := fun z => (γ.apply_symm_apply (v.1 (γ z))).symm
  (a (conjByStabilizingAut γ⁻¹.toRingEquiv (fun z => ⟨fun i => γ.apply_symm_apply z ▸ galois_apply_mem_adjoin_pair h γ i, galois_apply_mem_adjoin_pair h _⟩) v) v this).trans (b _ v this).symm
theorem proj_apply_rootOfUnity (γ : GaloisGroupOverLine k u) {θ : Qb p} (q : θ ^ p ^ (m + 1) = 1) : π γ θ = θ := by
  obtain ⟨-, -, -, c, -, -, -, ζ, z, -⟩ := h
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨i, -, rfl⟩ := (z.map_of_injective (algebraMap k (Qb p)).injective).eq_pow_of_pow_eq_one q
  rw [map_pow]
  exact congrArg (· ^ i) ((algebraMap _ F).injective ((c γ _).symm.trans (γ.commutes (algebraMap k _ ζ))))
end
theorem exists_injective_tensor_to_functions {p : ℕ} [Fact p.Prime] {X V : Type} [AddCommGroup V] [Module ℚ_[p] V] {ι : V →ₗ[ℚ_[p]] X → ℚ_[p]} (n : Function.Injective ι) :
    ∃ J : ℂ_[p] ⊗[ℚ_[p]] V →ₗ[ℂ_[p]] X → ℂ_[p], (∀ c v x, J (c ⊗ₜ v) x = ι v x • c) ∧ Function.Injective J := by
  let J : ℂ_[p] ⊗[ℚ_[p]] V →ₗ[ℂ_[p]] X → ℂ_[p] := ((Algebra.linearMap ℚ_[p] ℂ_[p]).compLeft _ ∘ₗ ι).liftBaseChange ℂ_[p]
  have j : ∀ c v x, J (c ⊗ₜ v) x = ι v x • c := fun c v x => by simp [J, Algebra.smul_def, mul_comm]
  have ji : Function.Injective J := (injective_iff_map_eq_zero J).2 fun t e => by
    let b := Basis.ofVectorSpace ℚ_[p] ℂ_[p]
    classical
    refine (equivFinsuppOfBasisLeft b).map_eq_zero_iff.1 (Finsupp.ext fun i => n (funext fun x => ?_))
    have w : ∀ t, ι (equivFinsuppOfBasisLeft b t i) x = b.repr (J t x) i := fun t => by
      induction t with
      | zero => simp
      | tmul c v => simp [j, mul_comm]
      | add s t a b => simp only [map_add, Finsupp.add_apply, Pi.add_apply, a, b]
    rw [w, e]; simp
  exact ⟨J, j, ji⟩
theorem exists_cyclotomic_twisted_action {p : ℕ} [Fact p.Prime] {G : Type} [Group G] (π : G →* padicAbsGaloisGroup p) : ∃ S : G →* End ℚ_[p] ℂ_[p], (∀ γ c, chi p (π γ) * π γ • c = S γ c) ∧
    ∀ γ (θ : Qb p), π γ θ = θ → ∀ c, S γ (algebraMap _ _ θ * c) = algebraMap _ _ θ * S γ c := by
  let r := (MulSemiringAction.toRingAut (padicAbsGaloisGroup p) ℂ_[p]).comp π
  have ra : ∀ γ q, r γ (algebraMap ℚ_[p] _ q) = algebraMap _ _ q := fun γ => padicAbsGalois_smul_algebraMap _
  have ch : ∀ γ τ, r γ (chi p τ) = chi p τ := fun γ τ => ra γ _
  let S : G →* End ℚ_[p] ℂ_[p] := ⟨⟨fun γ => ⟨⟨fun c => chi p (π γ) * r γ c, fun a b => by rw [map_add, mul_add]⟩, fun q c => by
    simp only [Algebra.smul_def, map_mul, ra, RingHom.id_apply]; ring⟩, LinearMap.ext fun c => by simp [chi]⟩,
    fun a b => LinearMap.ext fun c => show _ * _ = _ * r a (_ * _) by rw [map_mul (r a), ch]; simp [chi, mul_assoc]⟩
  refine ⟨S, fun _ _ => rfl, fun γ θ e c => show chi p (π γ) * r γ _ = _ * (chi p (π γ) * r γ c) from ?_⟩
  rw [map_mul (r γ), show r γ (algebraMap _ ℂ_[p] θ) = algebraMap _ _ (π γ θ) from padicAbsGalois_smul_coe _ θ, e, mul_left_comm]
section
variable {p : ℕ} [Fact p.Prime] {X V : Type} [AddCommGroup V] [Module ℚ_[p] V] {ι : V →ₗ[ℚ_[p]] X → ℚ_[p]} {J : ℂ_[p] ⊗[ℚ_[p]] V →ₗ[ℂ_[p]] X → ℂ_[p]} (j : ∀ c v x, J (c ⊗ₜ v) x = ι v x • c)
include j
theorem tensor_to_functions_map_apply {f : End ℚ_[p] V} {a b : X} (e : ∀ v, ι (f v) b = ι v a) (t) : (∀ s : End ℚ_[p] ℂ_[p], J (map s f t) b = s (J t a)) ∧ J (f.baseChange ℂ_[p] t) b = J t a := by
  induction t with
  | zero => simp
  | tmul c v => simp [j, e]
  | add s t a b => simp only [map_add, Pi.add_apply, a, b, implies_true, and_self]
theorem tensor_to_functions_mem_padicComplexHoms [Group X] [TopologicalSpace X] {S : Set X} (e : ∀ v, ι v ∈ H1 p S) (t) : J t ∈ PadicComplexHoms p S := by
  induction t with
  | zero => exact J.map_zero ▸ (padicComplexHomsSubmodule p S).zero_mem
  | tmul c v =>
    obtain ⟨q, q', q''⟩ := h1_mem.1 (e v)
    rw [funext (j c v)]
    exact ⟨q.smul continuous_const, fun x y => by simp only [q', add_smul], fun x o => by simp only [q'' x o, zero_smul]⟩
  | add s t a b => exact J.map_add s t ▸ (padicComplexHomsSubmodule p S).add_mem a b
theorem span_range_sum_le_range (n : ℕ) (f : ℕ → V → V) (c : ℕ → ℂ_[p]) : Submodule.span ℂ_[p] (Set.range fun v x => ∑ i ∈ Finset.range n, ι (f i v) x • c i) ≤ J.range := Submodule.span_le.2 (by
  rintro _ ⟨v, rfl⟩
  exact ⟨∑ i ∈ Finset.range n, c i ⊗ₜ f i v, funext fun x => by simp only [map_sum, Finset.sum_apply, j]⟩)
end
theorem exists_eigen_submodule_padicComplexHoms {p : ℕ} [Fact p.Prime] {k F : Type} [Field k] [Field F] [Algebra k F] {C : IntermediateField k F} (S : Set (Ge C)) (d : F → F) (θ : ℂ_[p]) :
    ∃ H : Submodule ℂ_[p] (Ge C → ℂ_[p]), ∀ l, l ∈ H ↔ l ∈ PadicComplexHoms p S ∧ CarriesFunctionTo d l (θ • l) := ⟨padicComplexHomsSubmodule p S ⊓ ⟨⟨⟨{l | CarriesFunctionTo d l (θ • l)}, fun a b s t e => by
      rw [smul_add, Pi.add_apply, a s t e, b s t e]; rfl⟩, fun _ _ _ => by simp⟩, fun c l a s t e => by rw [smul_comm, Pi.smul_apply, a s t e]; rfl⟩, fun _ => Submodule.mem_inf⟩
theorem commutantIsField_of_hypotheses (_ : CompleteCurveMapsFreeValues) (v1 : V1) : CommutantIsField := by
  rintro p _ F _ _ _ k u y π d m V _ _ ι g h nw si ⟨θ, pr, w, w0, li⟩ U
  obtain ⟨fd, -, cm, sp⟩ := v1 p F k u y π d m V ι g h nw
  obtain ⟨J, j, ji⟩ := exists_injective_tensor_to_functions nw.1
  obtain ⟨S, hS, hθ⟩ := exists_cyclotomic_twisted_action π
  have jm : ∀ (s : End ℚ_[p] ℂ_[p]) (γ : GaloisGroupOverLine k u) t, CarriesFunctionTo γ (fun v => s (J t v)) (J (map s (g γ) t)) := fun s γ t a b e => (tensor_to_functions_map_apply j (fun v => nw.2.1 γ v a b e) t).1 s
  have jh := tensor_to_functions_mem_padicComplexHoms j fun v => ((nw.2.2 _).1 ⟨v, rfl⟩).elim fun a ⟨b, _, e⟩ => e ▸ sub_mem b.2 a.2
  have hL : ∀ x, J x ∈ WeightOneMaps y π ∧ CarriesFunctionTo d (J x) (θ • J x) ↔ (∀ᶠ γ in nhds 1, map (S γ) (g γ) x = x) ∧ (g d).baseChange ℂ_[p] x = algebraMap _ ℂ_[p] θ • x := fun x => by
    have q : θ • J x = J (algebraMap _ ℂ_[p] θ • x) := by rw [map_smul, algebraMap_smul]
    have jd : CarriesFunctionTo d (J x) (J ((g d).baseChange ℂ_[p] x)) := fun a b e => (tensor_to_functions_map_apply j (fun v => nw.2.1 d v a b e) x).2
    simp only [WeightOneMaps, hS]
    exact ⟨fun a => ⟨a.1.2.mono fun γ e => ji (transport_unique₂ h γ (jm (S γ) γ x) e), ji ((transport_unique₂ h d jd a.2).trans q)⟩,
      fun a => ⟨⟨jh x, a.1.mono fun γ e => by have := jm (S γ) γ x; rwa [e] at this⟩, by rw [q, ← a.2]; exact jd⟩⟩
  have lw := (li w).2 ⟨1, (one_smul _ _).symm⟩
  obtain ⟨t, rfl⟩ : w ∈ J.range := by
    obtain ⟨H, hH⟩ := exists_eigen_submodule_padicComplexHoms (MaxProPUnramifiedKernel (Qb p)⟮u, y⟯ ∅ p : Set (Ge (Qb p)⟮u, y⟯)) d (algebraMap _ ℂ_[p] θ)
    have := (hH w).2 ⟨lw.1.1, by rw [algebraMap_smul]; exact lw.2⟩
    rw [(sp _ (pr.map_of_injective (algebraMap _ ℂ_[p]).injective) H (fun v x => ∑ i ∈ Finset.range (p ^ (m + 1)), ι (g (d ^ i) v) x • (algebraMap _ ℂ_[p] θ)⁻¹ ^ i) hH fun _ _ => rfl).1] at this
    exact span_range_sum_le_range j _ (fun i => g (d ^ i)) _ this
  exact isField_centralizer_of_irreducible g S d _ t (fun x => J x ∈ WeightOneMaps y π ∧ CarriesFunctionTo d (J x) (θ • J x)) hL (fun e => w0 (e ▸ J.map_zero)) lw (fun x a => by
    obtain ⟨c, e⟩ := (li (J x)).1 a
    exact ⟨algebraMap (Qb p) ℂ_[p] c, ji (by rw [map_smul, algebraMap_smul, e])⟩)
    (fun γ => hθ γ θ (proj_apply_rootOfUnity h γ pr.pow_eq_one)) cm si U.toSubgroup U.toOpenSubgroup.mem_nhds_one
end ProPGrothendieck.AbsoluteGenusZero.N
