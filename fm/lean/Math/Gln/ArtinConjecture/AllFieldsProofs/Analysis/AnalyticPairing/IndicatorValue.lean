import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.BoundaryVector.Fubini
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.BoundaryVector.Density
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.CriticalModule.IntegralBase
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Measure
import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalMeasure.Transposition
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFieldsProofs.AnalyticPairing.OneVal
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec ArtinAllFields.EF.Op.LocalMeasure
open ArtinAllFields.Cx.Lc (IsSch)
open ArtinAllFields.Cx (integ)
open ArtinAllFields.Kron (IsTest IsDist)
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (meas vecs triv adic adic_ite adic_sum)
open scoped ArtinSoluble.L.Vec.CoefficientExtension₂
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] (F : Model 𝔈 K)
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Site K E) (s : Bool)

def vA (U : Set (GL (Fin N) K)) (y : Vec.Pt K × Chars G ℂ_[p]) (α : Pole p (F.Idx N)) : ℂ_[p] := E.val inc (meas F s S (Z2 p) α U) y.2

theorem null (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [Algebra (Z2 p) Λ] [IsAdicComplete (maximalIdeal Λ) Λ]
    (U : Set (GL (Fin N) K)) : (fun α => meas F s S Λ α U) ∈ CoefficientExtension₂.nulls (Pole p (F.Idx N)) Λ E := (spec N F s S Λ).null U

theorem eventually_indicatorValue_union {U W : Set (GL (Fin N) K)} (u : IsTest (cpt K N) U) (w : IsTest (cpt K N) W) (d : Disjoint U W) :
    ∀ᶠ y in S.far 𝔈 ℂ_[p], ∀ α, vA F S s (U ∪ W) y α = vA F S s U y α + vA F S s W y α :=
  (S.of_near (CoefficientExtension₂.val_add isPoint_inc (null F S s (Z2 p) U) (null F S s (Z2 p) W))).mono fun y h α => by
    rw [vA, (spec N F s S (Z2 p)).dist α U W u.univ w.univ d]; exact h α

theorem ker {σ : Type} (t : Finset σ) (A : σ → Set (GL (Fin N) K)) (c : σ → ℂ_[p]) (h : ∀ i ∈ t, IsTest (cpt K N) (A i))
    (e : ∀ k, (∑ i ∈ t, if k ∈ A i then c i else 0) = 0) : ∀ᶠ y in S.far 𝔈 ℂ_[p], ∀ α, ∑ i ∈ t, c i * vA F S s (A i) y α = 0 := by
  let Y := Vec.Pt K × Chars G ℂ_[p]
  let V := Pole p (F.Idx N) → ℂ_[p]
  let R := Germ (S.far 𝔈 ℂ_[p]) V
  let C : ℂ_[p] →+* R := (Germ.coeRingHom (S.far 𝔈 ℂ_[p])).comp ((Pi.constRingHom Y V).comp (Pi.constRingHom (Pole p (F.Idx N)) ℂ_[p]))
  let m : Set (GL (Fin N) K) → R := fun U => ((vA F S s U : Y → V) : R)
  have d : IsDist (cpt K N) m := fun U W u w k => Germ.coe_eq.2 ((eventually_indicatorValue_union F S s u w k).mono fun y h => funext h)
  have z : (fun k => ∑ i ∈ t, if k ∈ A i then C (c i) else 0) = fun _ => (0 : R) := funext fun k => by
    refine .trans ?_ ((congrArg C (e k)).trans (map_zero C))
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [apply_ite C, map_zero]
  have := ArtinAllFields.Cx.Lc.integ_sum d (f := fun i k => if k ∈ A i then C (c i) else 0) fun i hi => IsSch.ite (h i hi) _
  rw [z, ArtinAllFields.Cx.Lc.integ_zero d.empty, Finset.sum_congr rfl fun i _ => ArtinAllFields.Cx.Lc.integ_ite d.empty (A i) (C (c i))] at this
  have q : ((∑ i ∈ t, fun (y : Y) α => c i * vA F S s (A i) y α : Y → V) : R) = ((0 : Y → V) : R) := by
    refine .trans ?_ this.symm
    refine (map_sum (Germ.coeRingHom (S.far 𝔈 ℂ_[p])) _ t).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [smul_eq_mul, mul_comm]; rfl
  refine (Germ.coe_eq.1 q).mono fun y h α => ?_
  have := congrFun h α
  simp only [Finset.sum_apply] at this
  exact this

theorem exists_J : ∃ J : (GL (Fin N) K → ℂ_[p]) →ₗ[ℂ_[p]] (Vec.Pt K × Chars G ℂ_[p] → Pole p (F.Idx N) → ℂ_[p]),
    ∀ A, IsTest (cpt K N) A → ∀ᶠ y in S.far 𝔈 ℂ_[p], ∀ α, J (A.indicator 1) y α = vA F S s A y α := by
  let T := {A : Set (GL (Fin N) K) // IsTest (cpt K N) A}
  let P := Finsupp.linearCombination ℂ_[p] fun A : T => (A.1.indicator 1 : GL (Fin N) K → ℂ_[p])
  let Q := Finsupp.linearCombination ℂ_[p] fun A : T => vA F S s A.1
  have gi {k V W : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] (P : V →ₗ[k] W) :
      ∃ R : W →ₗ[k] V, ∀ g ∈ LinearMap.range P, P (R g) = g := by
    obtain ⟨R, e⟩ := P.rangeRestrict.exists_rightInverse_of_surjective P.range_rangeRestrict
    obtain ⟨R, rfl⟩ := R.exists_extend
    exact ⟨R, fun g h => congrArg Subtype.val (LinearMap.congr_fun e ⟨g, h⟩)⟩
  obtain ⟨R, e⟩ := gi P
  refine ⟨Q ∘ₗ R, fun A hA => ?_⟩
  let a : T →₀ ℂ_[p] := R (A.indicator 1) - .single ⟨A, hA⟩ 1
  have mem : A.indicator 1 ∈ LinearMap.range P := ⟨.single ⟨A, hA⟩ 1, by simp [P]⟩
  have z : P a = 0 := by
    have : P (R (A.indicator 1)) = A.indicator 1 := e _ mem
    simp [a, this, P]
  refine (ker F S s a.support (·.1) a (fun i _ => i.2) fun k => ?_).mono fun y h α => ?_
  · simpa [P, Finsupp.linearCombination_apply, Finsupp.sum, Set.indicator_apply] using congrFun z k
  have : Q a y α = 0 := by simpa [Q, Finsupp.linearCombination_apply, Finsupp.sum] using h α
  simpa [a, Q, sub_eq_zero] using this

variable {S s}

theorem val_ring (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [Algebra (Z2 p) Λ] [IsAdicComplete (maximalIdeal Λ) Λ]
    {ι : Λ →+* ℂ_[p]} (hι : IsPoint ι) (e : ∀ z, ι (algebraMap _ Λ z) = inc z) (A : Set (GL (Fin N) K)) :
    ∀ᶠ y in S.far 𝔈 ℂ_[p], ∀ α, E.val ι (meas F s S Λ α A) y.2 = vA F S s A y α := by
  obtain ⟨c, ⟨m, hm⟩, -⟩ := null F S s (Z2 p) A
  refine (S.of_near (E.val_map_uniform hι E.isHom_id (algebraMap (Z2 p) Λ) c)).mono fun y h α => ?_
  rw [← map_meas F s S (Z2 p) S E.isHom_id (algebraMap (Z2 p) Λ) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) α, h m _ (hm α),
    show ι.comp (algebraMap (Z2 p) Λ) = inc from RingHom.ext e]
  rfl

theorem pairing_value_trivial_weight {Ψ : GL (Fin N) K → ℂ_[p]} (h : IsSch (cpt K N) Ψ) {x : Vec.Pt K} (alg : IsAlg x.χ) (le : ∀ σ, (N : ℤ) ≤ integerWeights x.χ σ) :
    Ψ ∈ BoundaryVector.dom N s x.χ ∧ tn F s Ψ x = dilate (x.n / 2 : ℕ) (tf F (triv N) s x.χ fun k => Ψ k • 1) := by
  have := tt_pol F (s := s) (φ := fun g => (x.χ g.det : ℂ_[p])⁻¹ • Ψ g) (Φ := fun g => Ψ g / sm x.χ g.det)
    (open LocalModelProperties Loc.Model in isCc_div ⟨h.1, h.2⟩ alg) (fun _ => 1) (k := integerWeights x.χ) (fun σ _ => le σ) fun g => by
      have : (sm x.χ g.det : ℂ_[p]) = (x.χ g.det : ℂ_[p]) / algHom (integerWeights x.χ) g.det := by simp [sm]
      simp [this]; field_simp
  obtain ⟨⟨h', c, u⟩, q⟩ := this
  exact ⟨⟨h', c, u⟩, by rw [BoundaryVector.dilatedDistribution_eq_dilate, q, tf_triv_eq_pol]⟩

theorem value {J : (GL (Fin N) K → ℂ_[p]) →ₗ[ℂ_[p]] (Vec.Pt K × Chars G ℂ_[p] → Pole p (F.Idx N) → ℂ_[p])}
    (hJ : ∀ A, IsTest (cpt K N) A → ∀ᶠ y in S.far 𝔈 ℂ_[p], ∀ α, J (A.indicator 1) y α = vA F S s A y α)
    {Ψ : GL (Fin N) K → ℂ_[p]} {ϰ : (Z2 p)ˣ →* ℂ_[p]ˣ} {n : ℕ} (n0 : n ≠ 0) (h : IsSch (cpt K N) Ψ)
    (e : ∀ z k, ϰ z * Ψ (cen N F z * k) = Ψ k) (r : ∀ k, Ψ k = 0 ∨ Ψ k ^ n = 1) :
    ∀ᶠ y in S.far 𝔈 ℂ_[p], IsAlg y.1.χ → (∀ σ, (N : ℤ) ≤ integerWeights y.1.χ σ) → ∀ α, (vecs F N).u s ϰ y.1.n y.1.χ * J Ψ y α = tn F s Ψ y.1 α := by
  have := NeZero.mk n0
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) n
  obtain ⟨Λ, _, _, _, _, _, _, ι, hι, inj, z, mem⟩ := exists_ring {ζ}
  have iv (k) : ι (invFun ι (Ψ k)) = Ψ k := invFun_eq <| RingHom.mem_range.1 <| (r k).elim (fun e => e ▸ zero_mem _) fun e =>
    ((hζ.map_of_injective (algebraMap _ ℂ_[p]).injective).eq_pow_of_pow_eq_one e).elim fun i q => q.2 ▸ pow_mem (mem ζ (by simp) (hζ.isOfFinOrder n0).norm_eq_one.le) i
  let f : GL (Fin N) K → Λ := fun k => invFun ι (Ψ k)
  have hf : IsSch (cpt K N) f := h.comp (invFun ι) (by simpa using leftInverse_invFun inj 0)
  let t := hf.finite.toFinset.erase 0
  have ht (v) (hv : v ∈ t) : IsTest (cpt K N) (f ⁻¹' {v}) := hf.fibre (Finset.ne_of_mem_erase hv)
  have sum {W : Type} [AddCommGroup W] (g : Λ →+ W) (k) : (∑ v ∈ t, if k ∈ f ⁻¹' {v} then g v else 0) = g (f k) := by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.sum_ite_eq]
    split_ifs with q
    · rfl
    · have : f k = 0 := by_contra fun n => q (Finset.mem_erase.2 ⟨n, hf.finite.mem_toFinset.2 ⟨k, rfl⟩⟩)
      rw [this, map_zero]
  have eJ : J Ψ = ∑ v ∈ t, ι v • J ((f ⁻¹' {v}).indicator 1) := by
    simp only [← map_smul, ← map_sum]
    refine congrArg J (funext fun k => ?_)
    simpa [Set.indicator_apply, f, iv] using (sum ι.toAddMonoidHom k).symm
  have ea (α) : (vecs F N).a S Λ s ⟨f, mem_lat_triv.2 hf⟩ α = ∑ v ∈ t, v • meas F s S Λ α (f ⁻¹' {v}) := by
    have : (⟨f, mem_lat_triv.2 hf⟩ : lat K Λ (triv N)) = ∑ v ∈ t.attach, v.1 • ⟨_, mem_lat_triv.2 (IsSch.ite (ht v.1 v.2) 1)⟩ := Subtype.ext (funext fun k => by
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_attach t fun v => if k ∈ f ⁻¹' {v} then v else 0]
      exact (sum (AddMonoidHom.id Λ) k).symm)
    rw [this, map_sum, Finset.sum_apply, ← Finset.sum_attach t]
    exact Finset.sum_congr rfl fun v _ => by rw [map_smul, Pi.smul_apply, meas_cpt F s S Λ (ht v.1 v.2) α]
  have c := hf.comp (fun v => ι v • (1 : (triv N).End K ℂ_[p])) (by simp)
  have val := ((vecs F N).isVectors S Λ).value s ⟨f, mem_lat_triv.2 hf⟩ ℂ_[p] ι hι z ϰ Unit (fun _ => 1) (fun _ k => ι (f k) • 1) (fun _ => ⟨c.1, c.2⟩)
    (fun _ z k => by rw [smul_smul]; simp only [f, iv, e]) fun k => by simp [coef_triv]
  filter_upwards [val, t.eventually_all.2 fun v hv => hJ _ (ht v hv), t.eventually_all.2 fun v _ => val_ring F Λ hι z (f ⁻¹' {v}),
    S.of_near (CoefficientExtension₂.val_lin hι t id fun v => null F S s Λ (f ⁻¹' {v}))] with y a b c d alg le α
  have q : J Ψ y α = E.val ι ((vecs F N).a S Λ s ⟨f, mem_lat_triv.2 hf⟩ α) y.2 := by
    rw [ea]
    have d := d α
    simp only [Finset.sum_apply, Pi.smul_apply, id] at d
    rw [d, eJ]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun v hv => by rw [b v hv α, c v hv α]
  have a := a ⟨alg, fun i => by have := le (F.emb (s, i)); simp [triv]; omega⟩ α
  rw [q, (pairing_value_trivial_weight F h alg le).2]
  simp only [Fintype.sum_unique, f, iv, smul_eq_mul, mul_one] at a ⊢
  exact a.symm

inductive Good : (GL (Fin N) K × GL (Fin N) K → ℂ_[p]) → Prop
  | pair (a b : GL (Fin N) K → ℂ_[p]) (ϰ : (Z2 p)ˣ →* ℂ_[p]ˣ) (n n' : ℕ) : n ≠ 0 → n' ≠ 0 → IsOfFinOrder ϰ → IsSch (cpt K N) a → IsSch (cpt K N) b →
      (∀ z k, ϰ z * a (cen N F z * k) = a k) → (∀ z k, ϰ z * b (cen N F z * k) = b k) → (∀ k, a k = 0 ∨ a k ^ n = 1) → (∀ k, b k = 0 ∨ b k ^ n' = 1) →
      Good fun k => a k.1 * b k.2

theorem mem_good {σ : Type} (t : Finset σ) (A B : σ → Set (GL (Fin N) K)) (hA : ∀ c ∈ t, IsTest (cpt K N) (A c)) (hB : ∀ c ∈ t, IsTest (cpt K N) (B c))
    {f : GL (Fin N) K × GL (Fin N) K → ℂ_[p]} (e : f = fun k => ∑ c ∈ t, (A c).indicator 1 k.1 * (B c).indicator 1 k.2)
    (inv : ∀ z k k', f (cen N F z * k, cen N F z⁻¹ * k') = f (k, k')) : f ∈ Submodule.span ℂ_[p] {g | Good F g} := by
  obtain ⟨ε, hε⟩ : ∃ ε : ((Z2 p)ˣ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], ∀ χ : (Z2 p)ˣ →* ℂ_[p], ε χ = if χ = 1 then 1 else 0 := by
    have li := linearIndependent_monoidHom (Z2 p)ˣ ℂ_[p]
    obtain ⟨ε, hε⟩ := LinearMap.exists_extend ((Finsupp.lapply (1 : (Z2 p)ˣ →* ℂ_[p])).comp li.repr)
    exact ⟨ε, fun χ => by
      have := LinearMap.congr_fun hε ⟨_, Submodule.subset_span ⟨χ, rfl⟩⟩
      simpa [li.repr_eq_single χ ⟨_, Submodule.subset_span ⟨χ, rfl⟩⟩ rfl, Finsupp.single_apply] using this⟩
  let P : (GL (Fin N) K × GL (Fin N) K → ℂ_[p]) →ₗ[ℂ_[p]] (GL (Fin N) K × GL (Fin N) K → ℂ_[p]) :=
    LinearMap.pi fun k => ε ∘ₗ LinearMap.pi fun z => LinearMap.proj (cen N F z * k.1, cen N F z⁻¹ * k.2)
  have Pf : P f = f := funext fun k => by
    change ε (fun z => f (cen N F z * k.1, cen N F z⁻¹ * k.2)) = _
    rw [show (fun z => f (cen N F z * k.1, cen N F z⁻¹ * k.2)) = f k • ⇑(1 : (Z2 p)ˣ →* ℂ_[p]) from funext fun z => by simpa using inv z k.1 k.2, map_smul, hε]
    simp
  let M := (Submodule.span ℂ_[p] {g | Good F g}).comap P
  let B₂ (b : GL (Fin N) K → ℂ_[p]) : (GL (Fin N) K → ℂ_[p]) →ₗ[ℂ_[p]] (GL (Fin N) K × GL (Fin N) K → ℂ_[p]) :=
    ⟨⟨fun a k => a k.1 * b k.2, fun a a' => by ext; simp [add_mul]⟩, fun r a => by ext; simp [mul_assoc]⟩
  let B₁ (a : GL (Fin N) K → ℂ_[p]) : (GL (Fin N) K → ℂ_[p]) →ₗ[ℂ_[p]] (GL (Fin N) K × GL (Fin N) K → ℂ_[p]) :=
    ⟨⟨fun b k => a k.1 * b k.2, fun a a' => by ext; simp [mul_add]⟩, fun r a => by ext; simp [mul_left_comm]⟩
  rw [← Pf]
  change f ∈ M
  rw [e, show (fun k : GL (Fin N) K × GL (Fin N) K => ∑ c ∈ t, (A c).indicator (1 : GL (Fin N) K → ℂ_[p]) k.1 * (B c).indicator 1 k.2) =
    ∑ c ∈ t, B₂ ((B c).indicator 1) ((A c).indicator 1) by ext; simp [B₂]]
  refine sum_mem fun c hc => ?_
  have sch {U : Set (GL (Fin N) K)} (u : IsTest (cpt K N) U) : IsSch (cpt K N) (U.indicator (1 : GL (Fin N) K → ℂ_[p])) := IsSch.ite u 1
  refine mem_of_central_eigenfunctions_mem F (M := M.comap (B₂ _)) (sch (hA c hc)) fun a ϰ n n0 fin ha ea ra => ?_
  change B₁ a ((B c).indicator 1) ∈ M
  refine mem_of_central_eigenfunctions_mem F (M := M.comap (B₁ a)) (sch (hB c hc)) fun b ϰ' n' n0' _ hb eb rb => ?_
  change P (fun k => a k.1 * b k.2) ∈ Submodule.span ℂ_[p] {g | Good F g}
  let χ : (Z2 p)ˣ →* ℂ_[p] := (Units.coeHom ℂ_[p]).comp (ϰ⁻¹ * ϰ')
  have hχ : χ = 1 ↔ ϰ' = ϰ := by
    rw [← (inv_mul_eq_one (a := ϰ) (b := ϰ')).trans eq_comm]
    exact ⟨fun q => MonoidHom.ext fun z => Units.ext (DFunLike.congr_fun q z), fun q => by simp [χ, q]⟩
  have Pe : P (fun k => a k.1 * b k.2) = (if χ = 1 then (1 : ℂ_[p]) else 0) • fun k => a k.1 * b k.2 := funext fun k => by
    change ε (fun z => a (cen N F z * k.1) * b (cen N F z⁻¹ * k.2)) = _
    rw [show (fun z => a (cen N F z * k.1) * b (cen N F z⁻¹ * k.2)) = (a k.1 * b k.2) • ⇑χ from funext fun z => by
      rw [← ea z k.1, ← eb z⁻¹ k.2, Pi.smul_apply, smul_eq_mul]
      have h1 : (ϰ' z : ℂ_[p]) * ϰ' z⁻¹ = 1 := by rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
      simp only [χ, MonoidHom.comp_apply, Units.coeHom_apply, MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul, Units.val_inv_eq_inv_val]
      field_simp
      linear_combination -(a (cen N F z * k.1) * b (cen N F z⁻¹ * k.2)) * h1, map_smul, hε]
    simp [mul_comm]
  rw [Pe]
  split_ifs with q
  · obtain rfl := hχ.1 q
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, b, _, n, n', n0, n0', fin, ha, hb, ea, eb, ra, rb⟩)
  · simp

theorem boxes {X : Type} [TopologicalSpace X] [T2Space X] {O : Set X} {U : Set (X × X)} (o : IsOpen U) (k : IsCompact U) (le : U ⊆ O ×ˢ O) :
    ∃ (σ : Type) (t : Finset σ) (A B : σ → Set X), (∀ c ∈ t, IsTest O (A c)) ∧ (∀ c ∈ t, IsTest O (B c)) ∧
      ∀ (R : Type) [CommSemiring R] x x', U.indicator (1 : X × X → R) (x, x') = ∑ c ∈ t, (A c).indicator 1 x * (B c).indicator 1 x' := by
  let sl (x' : X) : Set X := {x | (x, x') ∈ U}
  have cl : IsClosed U := k.isClosed
  have L := k.image continuous_fst
  have lc : IsLocallyConstant sl := (IsLocallyConstant.iff_eventually_eq _).2 fun x₀ => by
    refine (L.eventually_forall_of_forall_eventually (x₀ := x₀) (P := fun x' x => (x, x') ∈ U ↔ (x, x₀) ∈ U) fun x _ => ?_).mono fun x' h => Set.ext fun x => ?_
    · have sw : Tendsto (fun z : X × X => (z.2, z.1)) (𝓝 (x₀, x)) (𝓝 (x, x₀)) := continuous_swap.tendsto _
      have sx : Tendsto (fun z : X × X => (z.2, x₀)) (𝓝 (x₀, x)) (𝓝 (x, x₀)) := (continuous_snd.prodMk continuous_const).tendsto _
      by_cases q : (x, x₀) ∈ U
      · filter_upwards [sw.eventually (o.mem_nhds q), sx.eventually (o.mem_nhds q)] with z a b using iff_of_true a b
      · filter_upwards [sw.eventually (cl.isOpen_compl.mem_nhds q), sx.eventually (cl.isOpen_compl.mem_nhds q)] with z a b using iff_of_false a b
    · exact ⟨fun m => (h x ⟨_, m, rfl⟩).1 m, fun m => (h x ⟨_, m, rfl⟩).2 m⟩
  obtain ⟨t, ht, cov⟩ := (k.image continuous_snd).elim_nhds_subcover (fun x' => sl ⁻¹' {sl x'}) fun x' _ => (lc {sl x'}).mem_nhds rfl
  refine ⟨Set X, t.image sl, id, fun c => sl ⁻¹' {c}, fun c hc => ?_, fun c hc => ?_, fun R _ x x' => ?_⟩
  · obtain ⟨x', -, rfl⟩ := Finset.mem_image.1 hc
    exact ⟨L.of_isClosed_subset (cl.preimage (continuous_id.prodMk continuous_const)) fun x m => ⟨_, m, rfl⟩,
      o.preimage (continuous_id.prodMk continuous_const), fun x m => (le m).1⟩
  · obtain ⟨x', hx, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨⟨a, b⟩, m, rfl⟩ := ht x' hx
    have sub : sl ⁻¹' {sl b} ⊆ Prod.snd '' U := fun y (h : sl y = sl b) => ⟨(a, y), show a ∈ sl y from h.symm ▸ m, rfl⟩
    exact ⟨(k.image continuous_snd).of_isClosed_subset ⟨lc {sl b}ᶜ⟩ sub, lc {sl b}, fun y m => by
      obtain ⟨w, h, rfl⟩ := sub m; exact (le h).2⟩
  · simp only [id, Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, Pi.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    by_cases q : (x, x') ∈ U
    · obtain ⟨x₁, h₁, e₁⟩ := Set.mem_iUnion₂.1 (cov ⟨_, q, rfl⟩)
      rw [if_pos q, if_pos (Finset.mem_image.2 ⟨x₁, h₁, e₁.symm⟩), if_pos (show x ∈ sl x' from q)]
    · simp [show x ∉ sl x' from q, q]

theorem cen_comm (z : (Z2 p)ˣ) (k : GL (Fin N) K) : k * cen N F z = cen N F z * k := Units.ext <| by
  simp only [Units.val_mul, Vec.GroupRingFactorisation.coe_cen, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

def nest (L L' : (GL (Fin N) K → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) : (GL (Fin N) K × GL (Fin N) K → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] :=
  L ∘ₗ LinearMap.pi fun k => L' ∘ₗ LinearMap.pi fun k' => LinearMap.proj (k, k')

theorem nest_tensor (L L' : (GL (Fin N) K → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) (a b : GL (Fin N) K → ℂ_[p]) :
    nest L L' (fun k => a k.1 * b k.2) = L a * L' b := by
  change L (fun k => L' (a k • b)) = _
  rw [show (fun k => L' (a k • b)) = L' b • a from funext fun k => by simp [mul_comm], map_smul, smul_eq_mul, mul_comm]

theorem nest_sum {σ : Type} (t : Finset σ) (L L' : (GL (Fin N) K → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) (a b : σ → GL (Fin N) K → ℂ_[p]) :
    nest L L' (fun k => ∑ c ∈ t, a c k.1 * b c k.2) = ∑ c ∈ t, L (a c) * L' (b c) := by
  simp only [← nest_tensor, ← map_sum]
  congr 1; ext k; simp [Finset.sum_apply]

theorem far_alg : ∀ᶠ y in S.far 𝔈 ℂ_[p], IsAlg y.1.χ := S.of_far (P := fun x => IsAlg x.χ) (Vec.eventually_far.2 fun _ => ⟨0, fun _ _ h => h.isAlg⟩)

theorem posOn {x : Vec.Pt K} (alg : IsAlg x.χ) (le : ∀ σ, (N : ℤ) ≤ integerWeights x.χ σ) (t : Bool) : F.PosOn t (triv N) x.χ :=
  ⟨alg, fun i => by have := le (F.emb (t, i)); simp [triv]; omega⟩

theorem product {ϰ : (Z2 p)ˣ →* ℂ_[p]ˣ} (fin : IsOfFinOrder ϰ) : ∀ᶠ y in S.far 𝔈 ℂ_[p], y.1.η = 1 → IsAlg y.1.χ → (∀ σ, (N : ℤ) ≤ integerWeights y.1.χ σ) →
    (vecs F N).u s ϰ y.1.n y.1.χ * (vecs F N).u (!s) ϰ y.1.n y.1.χ * fac F (triv N) y.1 = 1 := by
  filter_upwards [S.of_far ((vecs F N).isScalars.product ϰ fin)] with y h η alg le
  have := h (posOn F alg le)
  rw [show y.1.η₂ = 1 by simp [Vec.Pt.η₂, η], map_one, Units.val_one, one_mul] at this
  rw [fac]
  cases s <;> simp only [Bool.not_false, Bool.not_true] <;> linear_combination this

theorem main (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [Algebra (Z2 p) Λ] [IsAdicComplete (maximalIdeal Λ) Λ]
    {ι : Λ →+* ℂ_[p]} (hι : IsPoint ι) (hz : ∀ z, ι (algebraMap _ Λ z) = inc z) {U : Set (GL (Fin N) K × GL (Fin N) K)}
    (o : IsOpen U) (cU : IsCompact U) (le : U ⊆ cpt K N ×ˢ cpt K N)
    (inv : ∀ z k k', (cen N F z * k, cen N F z⁻¹ * k') ∈ U ↔ (k, k') ∈ U) :
    (∀ α β, (_root_.ArtinAllFields.EF.Op.mu F s S Λ (fun k => _root_.ArtinAllFields.EF.Op.mu F (!s) S Λ (fun k' => U.indicator 1 (k, k')) β) α).IsOver) ∧
    ∀ᶠ y in S.far 𝔈 ℂ_[p], y.1.η = 1 → (∀ σ, (N : ℤ) ≤ integerWeights y.1.χ σ) → fac F (triv N) y.1 ≠ 0 ∧ ∀ α β,
      E.val ι (_root_.ArtinAllFields.EF.Op.mu F s S Λ (fun k => _root_.ArtinAllFields.EF.Op.mu F (!s) S Λ (fun k' => U.indicator 1 (k, k')) β) α) y.2 =
        fac F (triv N) y.1 * tn F s (fun k => tn F (!s) (fun k' => U.indicator 1 (k, k')) y.1 β) y.1 α := by
  obtain ⟨σ, t, A, B, hA, hB, eU⟩ := boxes o cU le
  have sc {W : Type} [AddCommGroup W] {V : Set (GL (Fin N) K)} (h : IsTest (cpt K N) V) (w : W) : IsSch (cpt K N) fun k => if k ∈ V then w else 0 := IsSch.ite h w
  have eM (α β) : _root_.ArtinAllFields.EF.Op.mu F s S Λ (fun k => _root_.ArtinAllFields.EF.Op.mu F (!s) S Λ (fun k' => U.indicator 1 (k, k')) β) α =
      ∑ c ∈ t, meas F s S Λ α (A c) * meas F (!s) S Λ β (B c) := by
    have d (s' : Bool) (α) := (spec N F s' S Λ).dist α
    have inner (k) : _root_.ArtinAllFields.EF.Op.mu F (!s) S Λ (fun k' => U.indicator 1 (k, k')) β = ∑ c ∈ t, if k ∈ A c then meas F (!s) S Λ β (B c) else 0 := by
      have q : (fun k' => U.indicator (1 : GL (Fin N) K × GL (Fin N) K → E.𝔸 Λ) (k, k')) =
          fun k' => ∑ c ∈ t, if k' ∈ B c then (A c).indicator 1 k else 0 := funext fun k' => (eU _ k k').trans (Finset.sum_congr rfl fun c _ => by simp [Set.indicator_apply])
      rw [_root_.ArtinAllFields.EF.Op.mu, q, adic_sum (d _ β) fun c hc => .of_isSchwartz (sc (hB c hc) _)]
      exact Finset.sum_congr rfl fun c hc => by
        rw [adic_ite (d _ β) (hB c hc).univ, Set.indicator_apply, Pi.one_apply, mul_ite, mul_one, mul_zero]
    rw [funext inner, _root_.ArtinAllFields.EF.Op.mu, adic_sum (d _ α) fun c hc => .of_isSchwartz (sc (hA c hc) _)]
    exact Finset.sum_congr rfl fun c hc => adic_ite (d _ α) (hA c hc).univ _
  refine ⟨fun α β => ?_, ?_⟩
  · rw [eM]; exact (Bdry.dagger _ _).sum_mem fun c _ => (Bdry.dagger _ _).mul_mem (meas_over F s S Λ α (A c)) (meas_over F (!s) S Λ β (B c))
  obtain ⟨J, hJ⟩ := exists_J (N := N) F S s
  obtain ⟨J', hJ'⟩ := exists_J (N := N) F S (!s)
  have hh : ∀ (s' : Bool) (x : Vec.Pt K) (α : Pole p (F.Idx N)), ∃ T : (GL (Fin N) K → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p],
      ∀ φ ∈ BoundaryVector.dom N s' x.χ, tn F s' φ x α = T φ := fun s' x α => BoundaryVector.exists_form F s' x α
  choose T hT using hh
  let ev (J : (GL (Fin N) K → ℂ_[p]) →ₗ[ℂ_[p]] (Vec.Pt K × Chars G ℂ_[p] → Pole p (F.Idx N) → ℂ_[p])) (y : Vec.Pt K × Chars G ℂ_[p]) (α : Pole p (F.Idx N)) : (GL (Fin N) K → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] := LinearMap.proj (R := ℂ_[p]) α ∘ₗ LinearMap.proj y ∘ₗ J
  let M : Submodule ℂ_[p] (GL (Fin N) K × GL (Fin N) K → ℂ_[p]) :=
    { carrier := {g | ∀ᶠ (y : Vec.Pt K × Chars G ℂ_[p]) in S.far 𝔈 ℂ_[p], y.1.η = 1 → IsAlg y.1.χ → (∀ σ, (N : ℤ) ≤ integerWeights y.1.χ σ) → ∀ α β,
        nest (ev J y α) (ev J' y β) g = fac F (triv N) y.1 * nest (T s y.1 α) (T (!s) y.1 β) g}
      zero_mem' := by
        simp only [Set.mem_setOf_eq]
        exact .of_forall fun y _ _ _ α β => by simp
      add_mem' := fun {f g} a b => by
        simp only [Set.mem_setOf_eq] at a b ⊢
        exact (a.and b).mono fun y h η alg le α β => by rw [map_add, map_add, h.1 η alg le α β, h.2 η alg le α β, mul_add]
      smul_mem' := fun r g a => by
        simp only [Set.mem_setOf_eq] at a ⊢
        exact a.mono fun y h η alg le α β => by rw [map_smul, map_smul, h η alg le α β, smul_eq_mul, smul_eq_mul, mul_left_comm] }
  have memU : U.indicator (1 : GL (Fin N) K × GL (Fin N) K → ℂ_[p]) ∈ M := by
    refine Submodule.span_le.2 ?_ (mem_good F t A B hA hB (funext fun k => eU ℂ_[p] k.1 k.2) fun z k k' => ?_)
    · rintro g ⟨a, b, ϰ, n, n', n0, n0', fin, ha, hb, ea, eb, ra, rb⟩
      show ∀ᶠ (y : Vec.Pt K × Chars G ℂ_[p]) in S.far 𝔈 ℂ_[p], y.1.η = 1 → IsAlg y.1.χ → (∀ σ, (N : ℤ) ≤ integerWeights y.1.χ σ) → ∀ α β,
        nest (ev J y α) (ev J' y β) (fun k => a k.1 * b k.2) = fac F (triv N) y.1 * nest (T s y.1 α) (T (!s) y.1 β) (fun k => a k.1 * b k.2)
      filter_upwards [value F hJ n0 ha ea ra, value F hJ' n0' hb eb rb, product (N := N) F (s := s) fin] with y va vb pr η alg le α β
      rw [nest_tensor, nest_tensor, ← hT s y.1 α a (pairing_value_trivial_weight F ha alg le).1, ← hT (!s) y.1 β b (pairing_value_trivial_weight F hb alg le).1, ← va alg le α, ← vb alg le β]
      change J a y α * J' b y β = _
      linear_combination -(J a y α * J' b y β) * pr η alg le
    · exact congrArg (fun P : Prop => if P then (1 : ℂ_[p]) else 0) (propext (inv z k k'))
  have cv : ∀ᶠ y in S.far 𝔈 ℂ_[p], ∀ α β, E.val ι (∑ c ∈ t, meas F s S Λ α (A c) * meas F (!s) S Λ β (B c)) y.2 =
      ∑ c ∈ t, E.val ι (meas F s S Λ α (A c)) y.2 * E.val ι (meas F (!s) S Λ β (B c)) y.2 := by
    choose u hu using fun c => null F S s Λ (A c)
    choose v hv using fun c => null F S (!s) Λ (B c)
    choose m hm using fun c => (hu c).1
    choose m' hm' using fun c => (hv c).1
    refine (S.of_near (E.eventually_conv hι (t.sup u ⊔ t.sup v))).mono fun y h α β => ?_
    have a (c) (hc : c ∈ t) := (hm c α).mono ((Finset.le_sup hc).trans (le_sup_left (b := t.sup v))) (Finset.le_sup (f := m) hc)
    have b (c) (hc : c ∈ t) := (hm' c β).mono ((Finset.le_sup hc).trans (le_sup_right (a := t.sup u))) (Finset.le_sup (f := m') hc)
    exact (Bdry.Conv.val_sum h t fun c hc => (a c hc).mul (b c hc)).trans (Finset.sum_congr rfl fun c hc => Bdry.Conv.val_mul h (a c hc) (b c hc))
  have one_fin : IsOfFinOrder (1 : (Z2 p)ˣ →* ℂ_[p]ˣ) := IsOfFinOrder.one
  filter_upwards [cv, memU, far_alg (S := S), product (N := N) F (s := s) one_fin, t.eventually_all.2 fun c hc => hJ _ (hA c hc), t.eventually_all.2 fun c hc => hJ' _ (hB c hc),
    t.eventually_all.2 fun c _ => val_ring F (s := s) Λ hι hz (A c), t.eventually_all.2 fun c _ => val_ring F (s := !s) Λ hι hz (B c)] with y hv hM alg pr jA jB rA rB η le
  refine ⟨right_ne_zero_of_mul_eq_one (pr η alg le), fun α β => ?_⟩
  have hM := hM η alg le α β
  rw [show U.indicator (1 : GL (Fin N) K × GL (Fin N) K → ℂ_[p]) = fun k => ∑ c ∈ t, (A c).indicator 1 k.1 * (B c).indicator 1 k.2 from funext fun k => eU ℂ_[p] k.1 k.2, nest_sum, nest_sum] at hM
  rw [eM, hv α β]
  refine .trans (Finset.sum_congr rfl fun c hc => ?_) (hM.trans (congrArg (fac F (triv N) y.1 * ·) ?_))
  · change _ = J _ y α * J' _ y β
    rw [jA c hc α, jB c hc β, rA c hc α, rB c hc β]
  have sl (k) : IsSch (cpt K N) fun k' => U.indicator (1 : GL (Fin N) K × GL (Fin N) K → ℂ_[p]) (k, k') := by
    simp only [eU]
    exact IsSch.sum fun c hc => by simpa only [smul_eq_mul] using (show IsSch (cpt K N) ((B c).indicator (1 : GL (Fin N) K → ℂ_[p])) from IsSch.ite (hB c hc) 1).const_smul ((A c).indicator (1 : GL (Fin N) K → ℂ_[p]) k)
  have sT (L : (GL (Fin N) K → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) : (fun k => L fun k' => U.indicator (1 : GL (Fin N) K × GL (Fin N) K → ℂ_[p]) (k, k')) = fun k => ∑ c ∈ t, L ((B c).indicator 1) • (A c).indicator 1 k := funext fun k => by
    rw [show (fun k' => U.indicator (1 : GL (Fin N) K × GL (Fin N) K → ℂ_[p]) (k, k')) = ∑ c ∈ t, (A c).indicator (1 : GL (Fin N) K → ℂ_[p]) k • (B c).indicator 1 by ext k'; simp [eU], map_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  rw [show (fun k => tn F (!s) (fun k' => U.indicator (1 : GL (Fin N) K × GL (Fin N) K → ℂ_[p]) (k, k')) y.1 β) = fun k => T (!s) y.1 β fun k' => U.indicator 1 (k, k') from
    funext fun k => hT (!s) y.1 β _ (pairing_value_trivial_weight F (sl k) alg le).1, sT]
  have outer : IsSch (cpt K N) fun k => ∑ c ∈ t, T (!s) y.1 β ((B c).indicator 1) • (A c).indicator (1 : GL (Fin N) K → ℂ_[p]) k :=
    IsSch.sum fun c hc => (show IsSch (cpt K N) ((A c).indicator (1 : GL (Fin N) K → ℂ_[p])) from IsSch.ite (hA c hc) 1).const_smul _
  rw [hT s y.1 α _ (pairing_value_trivial_weight F outer alg le).1, show (fun k => ∑ c ∈ t, T (!s) y.1 β ((B c).indicator 1) • (A c).indicator (1 : GL (Fin N) K → ℂ_[p]) k) =
    ∑ c ∈ t, T (!s) y.1 β ((B c).indicator 1) • (A c).indicator (1 : GL (Fin N) K → ℂ_[p]) by ext k; simp, map_sum]
  exact Finset.sum_congr rfl fun c _ => by rw [map_smul, smul_eq_mul, mul_comm]

end ArtinAllFieldsProofs.AnalyticPairing.OneVal
