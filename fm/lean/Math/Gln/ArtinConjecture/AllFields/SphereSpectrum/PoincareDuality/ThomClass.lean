import Gln.ArtinConjecture.AllFields.SphereSpectrum.PoincareDuality.AbstractFibre
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PoincareDuality.PathIntegral
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PoincareDuality.Defs
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PoincareDuality.FundamentalCycleDegree
import Gln.ArtinConjecture.AllFields.Chains.Duality
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Function
open scoped Classical TensorProduct
open ArtinSoluble.Z.K hiding ExactAt cob
namespace ArtinAllFields.SphereSpectrum.PoincareDuality₃
open Ch Ch.Fn MulAction
variable {p N : ℕ} [Fact p.Prime] {K P Q H V Y 𝒜 : Type} [Field K] [NumberField K] [Group P] [Group Q] [Group H] [AddCommGroup V] [Module ℝ V]

theorem mem_miss {s : List V} : s ∈ OrientedSphereDiagram.miss {0} ↔ ¬ HullContainsZero s := ⟨fun h k => h 0 k rfl, fun h _ k e => h (by rwa [show _ = (0 : V) from e] at k)⟩

theorem hullContainsZero_mono {s t : List V} (l : s ⊆ t) (h : HullContainsZero s) : HullContainsZero t := convexHull_mono l h

theorem IsCone.detects {X : Set V} {b : SubspaceFlagVertex K N → V} (h : IsCone X b) {Δ D c} (n : IsNeat Δ) (du : (tits K N).IsDual Δ D c) {θ : List V → ZMod p} (t : IsThom θ)
    {o} (m : o ∈ X) : Detects (tits K N) D Δ fun s => θ (-o :: s.map b) := by
  have v := Cut.valid_tits (K := K) (N := N)
  have su := du.toIsPer.toSup
  refine ⟨fun M _ _ => h.bounds Δ n _ M θ t o m, _, su.smul (∑ᶠ s, θ (-o :: s.map b) * c s)⁻¹,
    fun t => by rw [(su.lf v).del_smul, del_eq_zero.2 du.closed, zero_smul], ?_⟩
  simp only [pair, zsmul_eq_mul, ← mul_assoc, ← finsum_mul]
  exact mul_inv_cancel₀ (h.degree_ne v n du t m)

variable [NeZero N] [NumberField.IsTotallyComplex K] [StableData p] [Stable p] {ι : GeneralLinearOver K N →* P} {q : P →* Q} [MulAction P Y] [MulAction (GeneralLinearOver K N) Y]
  [MulAction (GeneralLinearOver K N) 𝒜] [TopologicalSpace Y] [ContinuousConstSMul P Y] {F : Fam p (SubspaceFlagVertex K N) fun _ : SingleObj P => Y → ZMod p} {ℓ : Y → 𝒜}

theorem finite_image (lc : IsLocallyConstant ℓ) {Z} (c : IsCompact Z) : (ℓ '' Z).Finite :=
  let _ : TopologicalSpace 𝒜 := ⊥
  have : DiscreteTopology 𝒜 := ⟨rfl⟩
  (c.image lc.continuous).finite_of_discrete

theorem compact_preimage (cp : ∀ y, IsCompact (ℓ ⁻¹' {ℓ y})) {A : Set 𝒜} (f : A.Finite) : IsCompact (ℓ ⁻¹' A) := by
  rw [← Set.preimage_inter_range, ← Set.biUnion_preimage_singleton]
  exact (f.inter_of_left _).isCompact_biUnion fun _ ⟨_, y, e⟩ => e ▸ cp y

theorem mem_schwartz_iff_locallyConstant_finite_image {k : Type} [CommRing k] (lc : IsLocallyConstant ℓ) (cp : ∀ y, IsCompact (ℓ ⁻¹' {ℓ y})) (a) :
    a ∈ OrientedSphereDiagram.schwartzFunctions₃ k Y ↔ IsLocallyConstant a ∧ (ℓ '' support a).Finite :=
  and_congr_right' ⟨fun h => (finite_image lc h).subset (Set.image_mono subset_closure),
    fun h => .intro' (compact_preimage cp h) ⟨lc _ᶜ⟩ fun y n => by_contra fun e => n ⟨y, e, rfl⟩⟩

theorem IsCover.tits_sph (h : IsCover F (tits K N) ι (OrientedSphereDiagram.schwartzFunctions₃ _ Y)) (ex : IsGrpExt ι q) (hι : ∀ γ (y : Y), ι γ • y = γ • y) (ov : PoincareDuality₃.Over (tits K N) ℓ)
    (cp : ∀ y, IsCompact (ℓ ⁻¹' {ℓ y})) (neat : ∀ a : 𝒜, IsNeat (stabilizer (GeneralLinearOver K N) a)) {R : Representation ℝ H V} {L : Pic p H} (hL : IsSphere R L)
    (dim : Module.finrank ℝ V = dimX K N - 1 + 1) (w : P →* H) {O : Set V} {b : SubspaceFlagVertex K N → V} (cone : IsCone O b) (hb : ∀ g v, b (F.act (arr g) v) = R (w g) (b v))
    {o : V} (pos : ∀ g, R g o ∈ O) {ρ : GeneralLinearOver K N → (Y → ZMod p) → Y → ZMod p} (hρ : ∀ γ a y, ρ γ a y = a ((ι γ)⁻¹ • y)) {T X : Cx p (SingleObj Q)} {x : Lift X}
    (e : ((tits K N).sys ρ (OrientedSphereDiagram.schwartzFunctions₃ (ZMod p) Y)).Ch ≃+ Sp X) (pr : F.SphCo (Pic.comap w L)⁻¹ q.toFunctor x 0 fun _ s a => e (Sys.of _ s a)) {t : Lift T} {ε f}
    (se : Sph (𝟭 _) t (MeanDiagram.const p _ (ZMod p)).lift 0 ε) (qe : ∀ i, IsQuasiIsomorphism (ε i)) (m : IsMap (𝟭 _) T X (dimX K N - 1 : ℕ) f) : Sph (𝟭 _) t x (dimX K N - 1 : ℕ) f := by
  have st (a : 𝒜) : stab (toPermHom (GeneralLinearOver K N) 𝒜) [a] = stabilizer _ a := Subgroup.ext fun _ => mem_stab₁
  obtain ⟨fu, fund⟩ := exists_fund_tits (toPermHom (GeneralLinearOver K N) 𝒜)
  simp only [st, neat, Set.setOf_true] at fund
  generalize dimX K N - 1 = D at *
  obtain ⟨v, θ, sθ, len, th⟩ := hL
  rw [dim] at sθ len
  replace th : IsThom fun s => θ (s.map (1, ·)) := ⟨fun s => not_imp_comm.1 (th.len s), fun s n => by_contra fun k => n (th.supp s (mem_miss.2 k)),
    congrFun th.closed, fun β k => th.ne β fun s m => by_contra fun n => mem_miss.1 m (k s n)⟩
  have hit (g) (s : List V) : HullContainsZero (s.map (R g)) ↔ HullContainsZero s := by
    simpa only [mem_miss, not_iff_not] using OrientedSphereDiagram.map_miss_zero (R g) (R.apply_bijective g).1 (s := s)
  have b₀ : IsSub (v.fam.toAct.comap w.toFunctor) fun _ s => ¬ HullContainsZero (s.map Prod.snd) :=
    ⟨fun _ _ _ l => mt (hullContainsZero_mono (List.map_subset _ l)), fun (g : P) s => by rw [← hit (w g), List.map_map, List.map_map]; exact id⟩
  have k : (cells (.const p _ (ZMod p)) (isSub_const _ True) b₀).Hom v.fam w.toFunctor id fun _ _ a => a :=
    .strict _ (fun _ _ => rfl) (by simp) (by simp [mem_miss]) (fun _ _ _ => rfl) (fun _ _ => rfl) fun _ => .id
  have s₀ : IsSph b₀ (Pic.comap w L) (D + 1) θ := ⟨(sθ.pull k).congr (by simp)⟩
  let M (τ : List P) (σ) := Meets b (τ.map fun g => (⟨R (w g) o, pos _⟩ : O)) σ
  have hM (τ σ) : M τ σ ↔ HullContainsZero (τ.map (fun g => -R (w g) o) ++ σ.map b) := by unfold M Meets; rw [List.map_map]; rfl
  have mono {τ τ' σ σ'} (a : τ ⊆ τ') (c : σ ⊆ σ') : M τ σ → M τ' σ' := by
    rw [hM, hM]; exact hullContainsZero_mono (by simp [List.map_subset _ a, List.map_subset _ c])
  have inv (g : P) (τ : List P) (σ) : M (τ.map (g • ·)) (List.map (F.act (arr g)) σ) → M τ σ := by
    rw [hM, hM]; exact fun k => (hit (w g) _).1 (by simpa [comp_def, hb] using k)
  have meet (τ) : IsMeet 𝒜 (tits K N) (M τ) := ⟨fun σ k => (cone.cell _ _ k).2, fun a => cone.finite _ (neat a) _⟩
  have b₁ : IsSub ((Act.smul P P).prod F.toAct) fun _ s => ¬ M (s.map Prod.fst) (s.map Prod.snd) :=
    ⟨fun _ _ _ l => mt (mono (List.map_subset _ l) (List.map_subset _ l)), fun g s => mt fun k => inv g _ _ (by simp only [List.map_map] at k ⊢; exact k)⟩
  let π (v : (P × SubspaceFlagVertex K N) × Bool) : H × V := (w v.1.1, bif v.2 then b v.1.2 else -R (w v.1.1) o)
  have key {r : List _} (k : HullContainsZero ((r.map π).map Prod.snd)) (τ σ) (a : ∀ x, (x, false) ∈ r → x.1 ∈ τ) (c : ∀ x, (x, true) ∈ r → x.2 ∈ σ) : M τ σ := by
    refine (hM ..).2 (hullContainsZero_mono (List.forall_mem_map.2 (List.forall_mem_map.2 ?_)) k)
    rintro ⟨x, _ | _⟩ m
    exacts [List.mem_append_left _ (List.mem_map_of_mem (a x m)), List.mem_append_right _ (List.mem_map_of_mem (c x m))]
  have all {B : Type} (f : P × SubspaceFlagVertex K N → B) (r : List _) {c : Bool} (x) (m : (x, c) ∈ r) : f x ∈ (r.map Prod.fst).map f :=
    List.mem_map_of_mem (List.mem_map_of_mem m)
  have sκ := s₀.path b₁ π (fun (g : P) x c => show π ((g * x.1, F.act (arr g) x.2), c) = (w g * _, R (w g) _) by cases c <;> simp [π, hb])
    (by
      rintro r (_ | _) z k
      · exact (cone.cell _ _ (key k _ [] (all _ r) fun x m => by simpa using z _ m)).2.1 rfl
      · exact (cone.cell _ _ (key k [] _ (fun x m => by simpa using z _ m) (all _ r))).1 rfl)
    fun r => mt fun k => key k _ _ (all _ r) (all _ r)
  obtain ⟨A, fA, hA⟩ := ov.cocpt
  refine h.top_sph ex hι ov fund (mem_schwartz_iff_locallyConstant_finite_image ov.lc cp)
    ⟨fun g : P => (g⁻¹ • ·) ⁻¹' (ℓ ⁻¹' A), fun g => .preimage ⟨⟨ov.lc Aᶜ⟩, ov.lc A⟩ (continuous_const_smul _), by simp [mul_smul]⟩ (by simp)
    (fun g => finite_image ov.lc ((Homeomorph.smul g⁻¹).isCompact_preimage.2 (compact_preimage cp fA))) (fun a => ?_) M mono (fun γ => h.act γ ▸ inv (ι γ)) meet sκ
    (fun s n => by_contra fun z => ?_) 1 (fun supp a => ?_) hρ e pr se qe m
  · obtain ⟨r, m, γ, rfl⟩ := hA a
    exact ⟨ι γ, fun y e => by simpa only [Set.mem_preimage, ← map_inv, hι, ov.ℓ_smul, e, inv_smul_smul]⟩
  · obtain ⟨r, l, -, -, z⟩ := exists_of_eilenbergZilber_ne_zero z
    exact z (len _ (by simp at l ⊢; omega))
  · have one {s σ} (l : s ⊆ -o :: List.map b σ) (n : θ (s.map (1, ·)) ≠ 0) : M [1] σ := (hM ..).2 (by simpa using hullContainsZero_mono l (th.hit s n))
    obtain ⟨Ψ, sΨ, eq⟩ := ez_prism_eq_cob_add_cone th.closed (D := D) (fun s n => by rw [th.len s n, dim]) (-o) (fun s l => by_contra fun n => ((meet _).cell [] (one l n)).1 rfl) b
    refine (meet [1]).detects ov.valid (cone.detects (neat a) (st a ▸ fund.dual a trivial) th (o := o) (by simpa using pos 1)) (fun σ => one (List.Subset.refl _)) supp
      (fun σ n => let ⟨_, l, n⟩ := sΨ σ n; one l n) (u := (-1) ^ D) (by simp) fun σ => .trans ?_ (eq σ)
    by_cases n : σ = []
    · simp [n]
    exact (eilenbergZilber_singleton_left _ n).trans ((eilenbergZilber_list_map _ id _ σ [false, true]).trans (by simp [comp_def, π]))

end ArtinAllFields.SphereSpectrum.PoincareDuality₃
