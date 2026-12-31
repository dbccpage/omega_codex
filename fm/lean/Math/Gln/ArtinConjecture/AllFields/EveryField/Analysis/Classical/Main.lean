import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Classical.Proportionality
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Classical.ReferenceFunction
open scoped ArtinSoluble.L.Vec.CoefficientExtension₂
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.An.ClassicalWeights
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec Filter Topology Function IsLocalRing
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu IsCont)
variable {p N : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] (F : Model 𝔈 K) (𝒱 : Weight N)
  [Fact (7 ≤ p)] (s : Bool) {G G' Λ Λ' : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Site K E)
  [CommGroup G'] [TopologicalSpace G'] [IsFiniteZpModule p G'] {E' : Edge p G'}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  [CommRing Λ'] [IsLocalRing Λ'] [IsNoetherianRing Λ'] [IsAdicComplete (maximalIdeal Λ') Λ'] [PComplete p Λ'] [Algebra (Z2 p) Λ']

variable {F 𝒱} (V : Vectors F 𝒱) (α β : Pole p (F.Idx N)) {ϰ : (Z2 p)ˣ →* Λˣ}

theorem exists_prim (h : ∀ᶠ z in 𝓝 1, ϰ z = 1) : ∃ f : lat K Λ 𝒱, HasNebentypus₂ F 𝒱 ϰ f ∧ IsUnit (f.1 1) := by
  obtain ⟨pr, c, e⟩ := GroupRingFactorisation.exists_continuous_center_equivariant (N := N) F
  obtain ⟨φ, r⟩ : ∃ φ, IsPrimitiveReferenceFunction F 𝒱 φ := ⟨_, isPrimitiveReferenceFunction_ref F 𝒱⟩
  have l : IsLocallyConstant ϰ := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by rw [← map_mul_left_nhds_one x, eventually_map]; simpa using h
  refine ⟨⟨fun k => ↑(ϰ (pr k))⁻¹ * algebraMap _ Λ (φ k), mul_lat (w := fun k => (ϰ (pr k))⁻¹.val) (CoefficientExtension₂.gen Λ ⟨φ, r.mem⟩).2 ((l.comp_continuous c).comp fun u => u⁻¹.val)⟩,
    hasNebentypus_iff.2 fun z x => ?_, (Units.isUnit _).mul (r.unit.map _)⟩
  dsimp only
  rw [mul_mul_mul_comm, ← map_mul, ← Units.val_mul, e, map_mul ϰ, mul_inv, mul_inv_cancel_left, ← congrFun (r.neb z) x]; rfl

variable (Λ) in
def wedge : lat K Λ 𝒱 →ₗ[Λ] lat K Λ 𝒱 →ₗ[Λ] E.𝔸 Λ := (LinearMap.mul Λ (E.𝔸 Λ)).compl₁₂ (.proj α ∘ₗ μ F 𝒱 s Λ S) (.proj β ∘ₗ V.a S Λ s) -
  (LinearMap.mul Λ (E.𝔸 Λ)).compl₁₂ (.proj α ∘ₗ V.a S Λ s) (.proj β ∘ₗ μ F 𝒱 s Λ S)

theorem wedge_apply (f g) : wedge s Λ S V α β f g = μ F 𝒱 s Λ S f α * V.a S Λ s g β - V.a S Λ s f α * μ F 𝒱 s Λ S g β := rfl

section
variable {S' : Site K E'} {π : G →ₜ* G'} (hπ : E.IsHom E' π) (e : ∀ z : Kˣ, ‖(z : K)‖ = 1 → π (S.π z) = S'.π z) (j : Λ →+* Λ') [IsLocalHom j]
  (hj : ∀ z : Z2 p, j (algebraMap _ Λ z) = algebraMap _ Λ' z)
include e hj

theorem map_μ {f : lat K Λ 𝒱} {f' : lat K Λ' 𝒱} (h : ∀ k, j (f.1 k) = f'.1 k) (α) : Edge.map hπ j (μ F 𝒱 s Λ S f α) = μ F 𝒱 s Λ' S' f' α :=
  (map_mu hπ e j hj (cont_alg (cont_lat f.2)) ((support_comp_subset (map_zero _) _).trans (supp_lat f.2)) α).trans
    (congrArg (mu F s S' Λ' · α) (funext fun k => (map_alg ..).trans (congrArg _ (h k))))

theorem map_wedge (z z' f g) : Edge.map hπ j (wedge s Λ S V α β (act F 𝒱 Λ z (CoefficientExtension₂.gen Λ f)) (act F 𝒱 Λ z' (CoefficientExtension₂.gen Λ g))) =
    wedge s Λ' S' V α β (act F 𝒱 Λ' z (CoefficientExtension₂.gen Λ' f)) (act F 𝒱 Λ' z' (CoefficientExtension₂.gen Λ' g)) := by
  have h (z f k) : j ((act F 𝒱 Λ z (CoefficientExtension₂.gen Λ f)).1 k) = (act F 𝒱 Λ' z (CoefficientExtension₂.gen Λ' f)).1 k := by simp [act_apply, CoefficientExtension₂.gen, hj]
  simp only [wedge_apply, map_sub, map_mul, map_μ s S hπ e j hj (h _ _), V.map S S' hπ e j hj s _ _ (h _ _)]
end

theorem sum_wedge (H : Subgroup (Z2 p)ˣ) [Fintype (_ ⧸ H)] (o : ∀ᶠ z in 𝓝 1, z ∈ H) {f g : CoefficientExtension₂.integralCoefficients₂ K 𝒱}
    (hf : ∀ z ∈ H, act₀ F 𝒱 _ z f.1 = f) (hg : ∀ z ∈ H, act₀ F 𝒱 _ z g.1 = g) :
    ∑ q : _ ⧸ H, wedge s Λ S V α β (act F 𝒱 Λ q.out (CoefficientExtension₂.gen Λ f)) (act F 𝒱 Λ q.out⁻¹ (CoefficientExtension₂.gen Λ g)) = 0 := by
  have := Circ.hasQuad F
  obtain ⟨G₀, _, _, _, E₀, S₀, hS⟩ := exists_isUniv K
  obtain ⟨π, hπ, e⟩ := hS.exists_hom S
  obtain ⟨O, _, _, _, _, _, _, ι, j, _, hι, inj, hz, hj, _⟩ := exists_ring K (Monoid.exponent (_ ⧸ H))
  have := inj.isDomain ι
  have := ι.charZero
  have I : Injective (E₀.spec (algebraMap (Z2 p) O)) := by
    rw [RingHom.injective_iff_ker_eq_bot, Edge.ker_spec, (RingHom.injective_iff_ker_eq_bot _).1 fun a b e => inc_inj (by rw [← hz, e, hz]), Ideal.map_bot]
  have fix {f : CoefficientExtension₂.integralCoefficients₂ K 𝒱} {z} (h : act₀ F 𝒱 _ z f.1 = f) : act F 𝒱 O z (CoefficientExtension₂.gen O f) = CoefficientExtension₂.gen O f := Subtype.ext ((act₀_map F 𝒱 z f.1).trans (congrArg _ h))
  have := sum_eq_zero (act F 𝒱 O) H (wedge s O S₀ V α β) (fun ϰ k f g a b => by
    obtain ⟨e, n, u⟩ := exists_prim (F := F) (𝒱 := 𝒱) (o.mono k)
    rw [wedge_apply, cross s hι inj hS hz j hj V a b n u, sub_self]) (fun z m => fix (hf z m)) fun z m => fix (hg z m)
  simp only [← map_wedge (S' := S₀) s S₀ V α β (hom_id E₀) (fun _ _ => rfl) (algebraMap (Z2 p) O) fun _ => rfl] at this
  simp only [← map_wedge s S₀ V α β hπ e (algebraMap (Z2 p) Λ) fun _ => rfl]
  rw [← map_sum] at this ⊢
  rw [(map_eq_zero_iff _ I).1 this, map_zero]

theorem wedge_zero [IsDomain Λ] [CharZero Λ] {f g : lat K Λ 𝒱} (nf : HasNebentypus₂ F 𝒱 ϰ f) (ng : HasNebentypus₂ F 𝒱 ϰ g) : wedge s Λ S V α β f g = 0 := by
  classical
  obtain ⟨_, t, r, e, ef⟩ := CoefficientExtension₂.exists_gen f
  obtain ⟨_, t', r', e', eg⟩ := CoefficientExtension₂.exists_gen g
  obtain ⟨H, mem⟩ : ∃ H : Subgroup (Z2 p)ˣ, ∀ z, z ∈ H ↔ ∀ f ∈ t.image e ∪ t'.image e', act₀ F 𝒱 _ z f.1 = f :=
    ⟨{ carrier := {z | ∀ f ∈ t.image e ∪ t'.image e', act₀ F 𝒱 _ z f.1 = f}
       one_mem' _ _ := by rw [map_one]; rfl
       mul_mem' a b f m := by rw [map_mul, Module.End.mul_apply, b f m, a f m]
       inv_mem' a f m := (congrArg _ (a f m).symm).trans (Representation.inv_self_apply ..) }, fun _ => .rfl⟩
  have o : ∀ᶠ z in 𝓝 1, z ∈ H := by simp only [mem, eventually_all_finset]; exact fun f _ => smooth F (CoefficientExtension₂.gen (Z2 p) f).2
  have := H.quotient_finite_of_isOpen (H.isOpen_of_mem_nhds o)
  have := Fintype.ofFinite (_ ⧸ H)
  obtain ⟨B, hB⟩ : ∃ B : lat K Λ 𝒱 →ₗ[Λ] lat K Λ 𝒱 →ₗ[Λ] E.𝔸 Λ, ∀ f g, B f g = ∑ q : _ ⧸ H, wedge s Λ S V α β (act F 𝒱 Λ q.out f) (act F 𝒱 Λ q.out⁻¹ g) :=
    ⟨∑ q : _ ⧸ H, (wedge s Λ S V α β).compl₁₂ (act F 𝒱 Λ q.out) (act F 𝒱 Λ q.out⁻¹), fun _ _ => by simp only [LinearMap.sum_apply, LinearMap.compl₁₂_apply]⟩
  have z : B f g = 0 := eg ▸ (LinearMap.ker (B f)).sum_smul_mem r' fun j mj => ef ▸ (LinearMap.ker (B.flip (CoefficientExtension₂.gen Λ (e' j)))).sum_smul_mem r fun i mi =>
    (hB _ _).trans (sum_wedge s S V α β H o (fun z m => (mem z).1 m _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ mi)))
      fun z m => (mem z).1 m _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ mj)))
  have inv (z) : wedge s Λ S V α β (act F 𝒱 Λ z f) (act F 𝒱 Λ z⁻¹ g) = wedge s Λ S V α β f g := by
    conv_rhs => rw [← nf z, ← ng z⁻¹, LinearMap.map_smul₂, map_smul, smul_smul, map_inv ϰ, Units.mul_inv, one_smul]
  simp only [hB, inv, Finset.sum_const, ← Nat.cast_smul_eq_nsmul Λ] at z
  exact (smul_eq_zero.1 z).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

theorem exists_unit [IsDomain Λ] [CharZero Λ] (ϰ : (Z2 p)ˣ →* Λˣ) :
    ∃ l, IsUnit l ∧ ∀ f, HasNebentypus₂ F 𝒱 ϰ f → ∀ α, l * μ F 𝒱 s Λ S f α = V.a S Λ s f α := by
  by_cases h : ∀ᶠ z in 𝓝 1, ϰ z = 1
  · obtain ⟨g, n, u⟩ := exists_prim (F := F) (𝒱 := 𝒱) h
    obtain ⟨β, w, e⟩ : ∃ β w, μ F 𝒱 s Λ S g β * w = 1 := (mu_unit (cont_lat g.2) (supp_lat g.2) u).imp fun _ => IsUnit.exists_right_inv
    have k (f) (nf : HasNebentypus₂ F 𝒱 ϰ f) (α) : V.a S Λ s g β * w * μ F 𝒱 s Λ S f α = V.a S Λ s f α := by
      linear_combination w * (wedge_apply ..).symm.trans (wedge_zero s S V α β nf n) + V.a S Λ s f α * e
    obtain ⟨α, u⟩ := (V.isVectors S Λ).unit s g 1 u
    rw [← k g n] at u
    exact ⟨_, isUnit_of_mul_isUnit_left u, k⟩
  · refine ⟨1, isUnit_one, fun f n α => ?_⟩
    obtain rfl : f = 0 := Subtype.ext <| funext fun k => of_not_not fun ne => h <| (smooth F f.2).mono fun z e => by
      have : ϰ z * act₀ F 𝒱 Λ z f k = f.1 k := congrArg (·.1 k) (n z)
      rw [e] at this; exact Units.ext ((mul_eq_right₀ ne).1 this)
    simp

variable {C A : Type} [NormedField C] [NormedAlgebra ℂ_[p] C] [CompleteSpace C] [NormedCommRing A] [NormedAlgebra C A] [NormedAlgebra ℂ_[p] A]
  [IsScalarTower ℂ_[p] C A] [CompleteSpace A] [IsUltrametricDist A]

theorem isScal {l} (u : IsUnit l) {f : lat K (Z2 p) 𝒱} (n : HasNebentypus₂ F 𝒱 1 f) (e : ∀ α, l * mu F s S (Z2 p) (algebraMap (Z2 p) _ ∘ f.1) α = V.a S _ s f α)
    {ι : Λ →+* A} (hι : IsPt p ι) :
    IsScal C F S s (1 - 𝒱.low) ι (Edge.map (hom_id E) (algebraMap _ Λ) l) (fun x => algebraMap _ A (V.u s 1 x.n x.χ)) (algebraMap _ Λ ∘ f.1) := by
  obtain ⟨Φ, n, eq⟩ := n.coef (ι := inc) fun _ => rfl
  rw [MonoidHom.comp_one] at n
  have P : IsPoint ((algebraMap ℂ_[p] C).comp inc) := by simpa only [IsPoint, RingHom.comp_apply, norm_algebraMap'] using isPoint_inc (p := p)
  have L (χ : Kˣ →ₜ* ℂ_[p]ˣ) : (fun g : GL (Fin N) K => (χ g.det : ℂ_[p])⁻¹ • (algebraMap ℂ_[p] C).comp inc (f.1 g)) =
      algebraMapCLM ℂ_[p] C ∘ fun g => (χ g.det : ℂ_[p])⁻¹ • coef 𝒱 Φ g := eq ▸ funext fun g => ((algebraMapCLM ℂ_[p] C).map_smul ..).symm
  have : IsScal C F S s (1 - 𝒱.low) ((algebraMap ℂ_[p] C).comp inc) l (fun x => algebraMap _ C (V.u s 1 x.n x.χ)) f.1 := by
    refine ⟨u, ?_, ?_⟩ <;> simp only [e]
    · obtain ⟨c, ⟨m, o⟩, -⟩ := (V.isVectors S _).null s f
      exact ⟨max c m, fun α => (o α).mono le_sup_left le_sup_right⟩
    refine eventually_inf_principal.2 ?_
    filter_upwards [S.of_far (P := fun x => IsAlg x.χ) (Vec.eventually_far.2 fun _ => ⟨0, fun _ _ k => k.isAlg⟩), S.of_far (V.isScalars.ne_zero s 1 .one),
      (V.isVectors S _).value s f C _ P (fun _ => rfl) 1 Unit 1 (fun _ => Φ) (fun _ => n.cc) (fun _ => n.eq) (by simp [← eq, Algebra.smul_def])] with y alg ne val w
    have pos : F.PosOn s 𝒱 y.1.χ := ⟨alg, fun i => by linarith [w.2 (F.emb (s, i)) (by simp [cmType])]⟩
    refine ⟨(ne pos).isUnit.map _, fun α => ?_⟩
    obtain ⟨⟨_, _, d⟩, t⟩ := T1.coef (F := F) alg w.2 n.cc α
    rw [← Algebra.smul_def, ← val pos α, Fintype.sum_unique, ← t, Pi.one_apply, ← Algebra.algebraMap_eq_smul_one]
    simp only [tn, comp_apply, L]
    exact tt_map F d _ _
  have a := isAlg_algHom (K := K) fun _ => 1 - 𝒱.low
  obtain ⟨⟨h, _, d⟩, -⟩ := T1.coef (F := F) (s := s) (y := ⟨0, 1, _⟩) a.1 (fun σ _ => (congrFun a.2 σ).ge) n.cc ⟨1, fun _ => one_pos (α := ℚ)⟩
  simp only [IsScalarTower.algebraMap_apply ℂ_[p] C A]
  have _ : IsUltrametricDist C := .of_normedAlgebra ℂ_[p]
  exact this.map (S' := S) (hom_id E) (fun _ _ => rfl) (algebraMap _ Λ) (fun _ => rfl) (cont_lat f.2) (supp_lat f.2) (by rw [L]; exact ⟨h, _, d.map _⟩) P hι.1
    ⟨Algebra.ofId C A, continuous_algebraMap C A⟩ fun z => ((hι.2 z).trans (IsScalarTower.algebraMap_apply ℂ_[p] C A _)).symm

end ArtinAllFields.EF.An.ClassicalWeights
