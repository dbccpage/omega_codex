import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.ProductTorus.Existence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Taylor
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.RetractionTameTwist
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {m : Emb p u.K → ℤ} {R ν : Type} [CommRing R] [IsCNL R] [PComplete p R] [Fintype ν] [DecidableEq ν] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
open scoped An
theorem spreadA_free_quot {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [IsMulTorsionFree G] (N : Set G) :
    ∃ (s : ℕ) (τ : Fin s → G) (ev : G →ₜ* Multiplicative (Fin s → ℤ_[p])),
      (∀ i, ev (τ i) = .ofAdd (Pi.single i 1)) ∧ (∀ n ∈ N, ev n = 1) ∧
      ∀ {H : Type} [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] [IsMulTorsionFree H] (l : G →ₜ* H),
        (∀ n ∈ N, l n = 1) → ∃ h : Multiplicative (Fin s → ℤ_[p]) →ₜ* H, ∀ g, l g = h (ev g) := by
  obtain ⟨n, ⟨e⟩⟩ := IsFiniteZpModule.exists_basis (p := p) G
  let L : Submodule ℤ_[p] (Fin n → ℤ_[p]) :=
    { carrier := {c | ∀ g ∈ N, (e g).toAdd ⬝ᵥ c = 0}
      add_mem' := fun hx hy g hg => by rw [dotProduct_add, hx g hg, hy g hg, add_zero]
      zero_mem' := fun g _ => dotProduct_zero _
      smul_mem' := fun a c hc g hg => by rw [dotProduct_smul, hc g hg, smul_zero] }
  obtain ⟨s, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ_[p] (Fin n)) L
  have : NoZeroSMulDivisors ℤ_[p] ((Fin n → ℤ_[p]) ⧸ L) := by
    refine ⟨fun {a q} h => ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective L q
    refine or_iff_not_imp_left.2 fun ha => (Submodule.Quotient.mk_eq_zero L).2 fun g hg => ?_
    have := ((Submodule.Quotient.mk_eq_zero L).1 h) g hg
    rw [dotProduct_smul, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left ha
  have : Module.Free ℤ_[p] ((Fin n → ℤ_[p]) ⧸ L) := Module.free_of_finite_type_torsion_free'
  obtain ⟨sec, hsec⟩ := Module.projective_lifting_property L.mkQ LinearMap.id L.mkQ_surjective
  let π : (Fin n → ℤ_[p]) →ₗ[ℤ_[p]] L := (LinearMap.id - sec.comp L.mkQ).codRestrict L fun c => by
    have := LinearMap.congr_fun hsec (L.mkQ c)
    refine (Submodule.Quotient.mk_eq_zero L).1 ?_
    show L.mkQ _ = 0
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, map_sub] at this ⊢
    rw [this, sub_self]
  have hπ : ∀ c : L, π c = c := fun c => Subtype.ext (by
    simp [π, (Submodule.Quotient.mk_eq_zero L).2 c.2])
  let ev : G →ₜ* Multiplicative (Fin s → ℤ_[p]) :=
    { toFun := fun g => .ofAdd fun i => (e g).toAdd ⬝ᵥ (b i).1
      map_one' := by simp; rfl
      map_mul' := fun x y => by rw [map_mul, toAdd_mul, ← ofAdd_add]; congr 1; funext i; exact add_dotProduct _ _ _
      continuous_toFun := continuous_ofAdd.comp (continuous_pi fun i =>
        continuous_finsetSum _ fun j _ => ((continuous_apply j).comp (continuous_toAdd.comp (map_continuous e))).mul continuous_const) }
  let τ : Fin s → G := fun i => e.symm (.ofAdd fun j => b.repr (π (Pi.single j 1)) i)
  have hτ : ∀ i, ev (τ i) = .ofAdd (Pi.single i 1) := fun i => by
    show Multiplicative.ofAdd _ = _
    congr 1; funext k
    rw [show e (τ i) = _ from e.apply_symm_apply _, toAdd_ofAdd]
    have hk : ∑ j, (b k).1 j • b.repr (π (Pi.single j 1)) = b.repr (π (b k).1) := by
      conv_rhs => rw [← Finset.univ_sum_single (b k).1]
      simp only [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← map_smul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
    have hk := congrArg (fun f => f i) hk
    simp only [hπ, Module.Basis.repr_self, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at hk
    show ∑ j, _ * _ = _
    simp only [mul_comm] at hk ⊢
    rw [hk]; simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
  have hkill : ∀ m : G →ₜ* Multiplicative ℤ_[p], (∀ g ∈ N, m g = 1) → ∀ g, ev g = 1 → m g = 1 := fun m hm g hg => by
    let c : Fin n → ℤ_[p] := fun j => (m (e.symm (.ofAdd (Pi.single j 1)))).toAdd
    have hmc : ∀ x, (m x).toAdd = (e x).toAdd ⬝ᵥ c := fun x => by
      let D : Multiplicative (Fin n → ℤ_[p]) →ₜ* Multiplicative ℤ_[p] :=
        { toFun := fun y => .ofAdd (y.toAdd ⬝ᵥ c)
          map_one' := by simp
          map_mul' := fun y z => by rw [toAdd_mul, add_dotProduct, ofAdd_add]
          continuous_toFun := continuous_ofAdd.comp
            (continuous_finsetSum _ fun j _ => ((continuous_apply j).comp continuous_toAdd).mul continuous_const) }
      have hD : m.comp (e.symm : Multiplicative (Fin n → ℤ_[p]) →ₜ* G) = D := IsFiniteZpModule.pi_ext fun j => by
        show m (e.symm _) = Multiplicative.ofAdd _
        rw [toAdd_ofAdd, single_dotProduct, one_mul]; rfl
      have := congrArg Multiplicative.toAdd (DFunLike.congr_fun hD (e x))
      simp only [ContinuousMonoidHom.comp_toFun] at this
      rw [show (e.symm : Multiplicative (Fin n → ℤ_[p]) →ₜ* G) (e x) = x from e.symm_apply_apply x] at this
      exact this
    have hc : c ∈ L := fun x hx => by rw [← hmc, hm x hx]; rfl
    refine Multiplicative.toAdd.injective ((hmc g).trans ?_)
    have h1 : ∀ i, (e g).toAdd ⬝ᵥ (b i).1 = 0 := fun i => congrFun (congrArg Multiplicative.toAdd hg) i
    have h2 : ((∑ i, b.repr ⟨c, hc⟩ i • b i : L) : Fin n → ℤ_[p]) = c := congrArg Subtype.val (b.sum_repr ⟨c, hc⟩)
    rw [Submodule.coe_sum] at h2
    show _ = (0 : ℤ_[p])
    rw [← h2, dotProduct_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [Submodule.coe_smul, dotProduct_smul, h1, smul_zero]
  refine ⟨s, τ, ev, hτ, fun g hg => Multiplicative.toAdd.injective (funext fun i => (b i).2 g hg), fun {H} _ _ _ _ l hl => ?_⟩
  obtain ⟨lift, hlift⟩ := IsFiniteZpModule.exists_lift (p := p) τ
  refine ⟨l.comp lift, fun g => ?_⟩
  obtain ⟨k, ⟨eH⟩⟩ := IsFiniteZpModule.exists_basis (p := p) H
  have hev : ev (g / lift (ev g)) = 1 := by
    have : ev.comp lift = ContinuousMonoidHom.id _ := IsFiniteZpModule.pi_ext fun i => by
      show ev (lift _) = _
      rw [hlift, hτ]; rfl
    rw [map_div, show ev (lift (ev g)) = ev g from DFunLike.congr_fun this _, div_self']
  have : l (g / lift (ev g)) = 1 := eH.injective <| Multiplicative.toAdd.injective <| funext fun i => by
    have := hkill ((IsFiniteZpModule.coord i).comp ((eH : H →ₜ* Multiplicative (Fin k → ℤ_[p])).comp l))
      (fun x hx => by show IsFiniteZpModule.coord i (eH (l x)) = 1; rw [hl x hx, map_one, map_one]) _ hev
    rw [map_one]; exact congrArg Multiplicative.toAdd this
  rw [map_div] at this
  exact div_eq_one.1 this

theorem spreadA_t2 (H : Type) [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] : T2Space H := inferInstance

theorem spreadA_tuple_hom {H : Type} [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] (s : ℕ) :
    ∃ Ψ : (Fin s → H) → (Multiplicative (Fin s → ℤ_[p]) →ₜ* H), (∀ y i, Ψ y (.ofAdd (Pi.single i 1)) = y i) ∧
      (∀ v, Continuous fun y => Ψ y v) ∧ (∀ h, Ψ (fun i => h (.ofAdd (Pi.single i 1))) = h) := by
  have : T2Space H := spreadA_t2 (p := p) H
  choose Ψ hΨ using fun y : Fin s → H => IsFiniteZpModule.exists_lift (p := p) y
  refine ⟨Ψ, hΨ, fun v => ?_, fun h => IsFiniteZpModule.pi_ext fun i => hΨ _ i⟩
  have hm : ∀ y y', Ψ (y * y') = Ψ y * Ψ y' := fun y y' =>
    IsFiniteZpModule.pi_ext fun i => by simp [hΨ]
  let Φ : (Fin s → H) →* H := MonoidHom.mk' (fun y => Ψ y v) fun y y' => by rw [hm]; rfl
  have : (fun y => Ψ y v) = fun y => ∏ i, Φ.comp (MonoidHom.mulSingle (fun _ : Fin s => H) i) (y i) := funext fun y =>
    (congrArg Φ (Finset.univ_prod_mulSingle y).symm).trans (map_prod Φ _ _)
  rw [this]
  exact continuous_finsetProd _ fun i _ => (IsFiniteZpModule.continuous (p := p) _).comp (continuous_apply i)

theorem spreadA_d_continuous {K : PField p} [FiniteDimensional ℚ_[p] K] (T₀ : An.Torus K) : Continuous T₀.d := IsFiniteZpModule.continuous (p := p) T₀.d

theorem spreadA_ker_of_basis {K : PField p} [FiniteDimensional ℚ_[p] K] (T₀ : An.Torus K) {s : ℕ}
    (h : Multiplicative (Fin s → ℤ_[p]) →ₜ* T₀.G) (hb : ∀ i, T₀.d (h (.ofAdd (Pi.single i 1))) = 1) : ∀ v, T₀.d (h v) = 1 := by
  refine IsFiniteZpModule.apply_mem h T₀.d.ker ?_ fun i => hb i
  exact isClosed_eq (spreadA_d_continuous T₀) continuous_const

theorem spreadA_loc_site {a : F.G →* Rˣ} {e : ℤ} {T' : F.Lev} {𝒯₂ : An.Torus u.K} {π₂ : T'.LevelClassGroup →ₜ* 𝒯₂.G}
    {q : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T' → (𝒯₂.G →ₜ* 𝒯.G)} {a₂ : 𝒯₂.G →* Rˣ}
    (P : IsProd (X := X) (S := S) T' a e 𝒯₂ π₂ q a₂) {H : Type} [CommGroup H] [TopologicalSpace H] [T2Space H] (ev : 𝒯₂.G →ₜ* H)
    (hev : ∀ z, ev (𝒯₂.S.π z) = 1) (g : u.K.fixingSubgroup) : ev (π₂ (T'.toCl (B.loc F.K u.emb g))) = 1 := by
  refine congrFun (ArtinSoluble.L.Blk.denseRange_weilToGalois.equalizer (g := fun g => ev (π₂ (T'.toCl (B.loc F.K u.emb g)))) (h := fun _ => 1)
    ((map_continuous ev).comp ((map_continuous π₂).comp ((map_continuous T'.toCl).comp (map_continuous (B.loc F.K u.emb)))))
    continuous_const (funext fun w => ?_)) g
  have := (congrArg ev (P.isAt.here w)).trans (hev _)
  rw [cl, dif_pos (show B.dec u.emb ↑(weilToGalois w) ∈ F.G from (B.loc F.K u.emb (weilToGalois w)).2)] at this
  exact this

theorem spreadA_coords {a : F.G →* Rˣ} {e : ℤ} {T' : F.Lev} (dp : (X ⊔ S).DeepLE T') {𝒯₂ : An.Torus u.K} {π₂ : T'.LevelClassGroup →ₜ* 𝒯₂.G}
    {q : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T' → (𝒯₂.G →ₜ* 𝒯.G)} {a₂ : 𝒯₂.G →* Rˣ}
    (P : IsProd (X := X) (S := S) T' a e 𝒯₂ π₂ q a₂) (r₀ : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T') :
    ∃ (s : ℕ) (τ : Fin s → 𝒯₂.G) (ev : 𝒯₂.G →ₜ* Multiplicative (Fin s → ℤ_[p])),
      (∀ r i, 𝒯.an.d (q r (τ i) / q r₀ (τ i)) = 1) ∧ (∀ z, ev (𝒯₂.S.π z) = 1) ∧
      (∀ r, ∃ h : Multiplicative (Fin s → ℤ_[p]) →ₜ* 𝒯.G,
        (∀ i, h (.ofAdd (Pi.single i 1)) = q r (τ i) / q r₀ (τ i)) ∧ ∀ g, q r g = q r₀ g * h (ev g)) ∧
      (∀ U : Set (CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T'), IsOpen U → U.Nonempty →
        ∃ Bs : Fin s → Set 𝒯.G, (∀ i, IsOpen (Bs i) ∧ (Bs i ∩ {g | 𝒯.an.d g = 1}).Nonempty) ∧
          ∀ y : Fin s → 𝒯.G, (∀ i, y i ∈ Bs i ∧ 𝒯.an.d (y i) = 1) → ∃ r ∈ U, ∀ i, q r (τ i) / q r₀ (τ i) = y i) := by
  let W := (Gal.wildLev F).set \ (B.place u.emb).prime F.G
  let N : Set 𝒯₂.G := Set.range 𝒯₂.S.π ∪ π₂ '' {c | ∃ w ∈ W, ∃ g : F.G, ↑g ∈ w.D ∧ T'.toCl g = c}
  obtain ⟨s, τ, ev, hτ, hevN, huniv⟩ := spreadA_free_quot (p := p) N
  obtain ⟨Ψ, hΨ, hΨc, hΨi⟩ := spreadA_tuple_hom (p := p) (H := 𝒯.G) s
  have hd : ∀ r g, 𝒯.an.d (q r g / q r₀ g) = 1 := fun r g => by
    show 𝒯.an.d.toFun _ = _
    exact (map_div 𝒯.an.d _ _).trans (by rw [P.d, P.d, div_self'])
  have hq : ∀ (r : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T') c, q r (π₂ c) = r.1.φ c := fun r c => DFunLike.congr_fun (P.fac r) c
  have hN : ∀ r, ∀ n ∈ N, q r n / q r₀ n = 1 := by
    rintro r n (⟨z, rfl⟩ | ⟨c, ⟨w, hw, g, hg, rfl⟩, rfl⟩)
    · rw [P.site, P.site, div_self']
    · rw [hq, hq, r.1.away.triv w hw g hg, r₀.1.away.triv w hw g hg, div_self']
  have hh : ∀ r, ∃ h : Multiplicative (Fin s → ℤ_[p]) →ₜ* 𝒯.G,
      (∀ i, h (.ofAdd (Pi.single i 1)) = q r (τ i) / q r₀ (τ i)) ∧ ∀ g, q r g = q r₀ g * h (ev g) := fun r => by
    obtain ⟨h, hl⟩ := huniv (q r / q r₀) (hN r)
    exact ⟨h, fun i => by rw [← hτ, ← hl]; rfl, fun g => by rw [← hl]; exact (mul_div_cancel _ _).symm⟩
  refine ⟨s, τ, ev, fun r i => hd r _, fun z => hevN _ (.inl ⟨z, rfl⟩), hh, fun U hU ⟨r₁, hr₁⟩ => ?_⟩
  let K : Subgroup 𝒯.G := 𝒯.an.d.ker
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  obtain ⟨V', hV', rfl⟩ := isOpen_induced_iff.1 hV
  let Φ : (Fin s → 𝒯.G) → T'.LevelClassGroup → 𝒯.G := fun y c => r₀.1.φ c * Ψ y (ev (π₂ c))
  have hΦ : Continuous Φ := continuous_pi fun c => continuous_const.mul (hΨc _)
  let y₁ : Fin s → 𝒯.G := fun i => q r₁ (τ i) / q r₀ (τ i)
  have hy₁ : Φ y₁ = ⇑r₁.1.φ := by
    obtain ⟨h, hi, hg⟩ := hh r₁
    have e : Ψ y₁ = h := by rw [← hΨi h]; exact congrArg Ψ (funext fun i => (hi i).symm)
    funext c
    simp only [Φ, e, ← hq, hg]
  obtain ⟨Bs, hBs, hsub⟩ := isOpen_pi_iff'.1 (hV'.preimage hΦ) y₁ (show Φ y₁ ∈ V' by rw [hy₁]; exact hr₁)
  refine ⟨Bs, fun i => ⟨(hBs i).1, _, (hBs i).2, hd r₁ _⟩, fun y hy => ?_⟩
  have hdΨ : ∀ v, 𝒯.an.d (Ψ y v) = 1 := spreadA_ker_of_basis 𝒯.an (Ψ y) fun i => by rw [hΨ]; exact (hy i).2
  let φ : T'.LevelClassGroup →ₜ* 𝒯.G := r₀.1.φ * ((Ψ y).comp (ev.comp π₂))
  let r' : Retr 𝒯 (Gal.wildLev F) T' := ⟨φ, fun g => by
    show r₀.1.φ _ * Ψ y (ev (π₂ _)) = _
    rw [r₀.1.here, spreadA_loc_site P ev (fun z => hevN _ (.inl ⟨z, rfl⟩)) g, map_one, mul_one],
    ⟨fun w hw g hg => by
      show r₀.1.φ _ * Ψ y (ev (π₂ _)) = _
      rw [r₀.1.away.triv w hw g hg, one_mul, hevN _ (.inr ⟨_, ⟨w, hw, g, hg, rfl⟩, rfl⟩), map_one], fun w hw => absurd hw (Set.notMem_empty w)⟩⟩
  let r : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T' := ⟨r', fun g => by
    show 𝒯.d (r₀.1.φ _ * Ψ y _) = _
    rw [map_mul, r₀.2 g]
    exact (congrArg _ (hdΨ _)).trans (mul_one _)⟩
  refine ⟨r, hsub (Set.mem_univ_pi.2 fun i => (hy i).1), fun i => ?_⟩
  obtain ⟨c, hc⟩ := P.surj (τ i)
  rw [← hc, hq, hq, show r.1.φ c = r₀.1.φ c * Ψ y (ev (π₂ c)) from rfl, mul_div_cancel_left, hc, hτ, hΨ]

end ArtinAllFieldsProofs.RetractionTameTwist
