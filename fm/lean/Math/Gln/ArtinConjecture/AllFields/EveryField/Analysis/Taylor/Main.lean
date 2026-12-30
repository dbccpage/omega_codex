import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Taylor.HolomorphicCoefficients
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ContinuationRules.Main
noncomputable section
open scoped Classical PowerSeries
namespace ArtinAllFields.EF.An.MeasureTaylorSeries
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa Filter Topology
open scoped MC Diag
open ArtinSoluble.L.Loc (Curve Model Z2)
open Two.Aux
open MC (𝕆)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {R C G : Type} [CommRing R] [IsCNL R] [PComplete p R]
  [NormedField C] [NormedAlgebra ℂ_[p] C] [NormedAlgebra (PadicAlgCl p) C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [CompleteSpace C] [IsUltrametricDist C]
  [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (E : Edge p G) (𝒯 : Torus K) {F : Model 𝔈 K} {s : Bool} {b : ℤ} {φ : GL (Fin N) K → R} {β : R} (hβ : β - 1 ∈ maximalIdeal R)
local notation "𝐙" => Multiplicative ℤ_[p]

def edge : Edge p (G × 𝐙) where
  ℓ := E.ℓ.comp (.fst G 𝐙)
  D := E.D.prod ⊥
  zpFinite := IsFiniteZpModule.subgroup _ ((isCompact_iff_compactSpace.2 (have := E.zpFinite; inferInstanceAs (CompactSpace E.D))).isClosed.prod isClosed_singleton)
  γ := (E.γ, 1)
  γ_mem := ⟨E.γ_mem, rfl⟩
  ℓ_γ := E.ℓ_γ
  norm_le _ m := E.norm_le _ m.1

abbrev more : Torus K where
  G := 𝒯.G × 𝐙
  E := edge 𝒯.E
  S := ⟨(ContinuousMonoidHom.inl _ 𝐙).comp 𝒯.S.π, fun u h => ⟨𝒯.S.mem u h, rfl⟩, 𝒯.S.ker⟩
  alone := ⟨fun u h e => 𝒯.alone.inj u h (congrArg Prod.fst e), fun _ m => (𝒯.alone.onto _ m.1).imp fun _ h => ⟨h.1, Prod.ext h.2 (Eq.symm m.2)⟩⟩
  d := 𝒯.d.comp (.fst _ _)
  d_eq g := 𝒯.d_eq g.1
  d_loc := 𝒯.d_loc

theorem tay_of (g : G) : tay p G hβ (of R (g, 1) - 1) = .C (of R g - 1) := by rw [← tay_inl (p := p) hβ, map_sub (inl ..), inl_of, map_one]
theorem tay_alg (a : R) : tay p G hβ (algebraMap R _ a) = .C (algebraMap R _ a) := by rw [← tay_inl (p := p) hβ, inl_alg]

theorem tay_le {S : Type} [CommRing S] (J : Ideal S) (f : S →+* R) : J.map ((algebraMap R _).comp f) ⊔ augIdeal R {g | g ∈ (edge E).D ∧ (edge E).ℓ g = 1} ≤
    ((J.map ((algebraMap R _).comp f) ⊔ augIdeal R {g | g ∈ E.D ∧ E.ℓ g = 1}).map PowerSeries.C).comap (tay p G hβ) := by
  refine sup_le (Ideal.map_le_iff_le_comap.2 fun a m => ?_) (augIdeal_le.2 ?_)
  · rw [Ideal.mem_comap, Ideal.mem_comap, RingHom.comp_apply, tay_alg]; exact Ideal.mem_map_of_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ m))
  · rintro ⟨g, z⟩ ⟨⟨m, rfl : z = 1⟩, k⟩
    rw [Ideal.mem_comap, tay_of]; exact Ideal.mem_map_of_mem _ (Ideal.mem_sup_right (of_sub_one_mem_augIdeal ⟨m, k⟩))

include hβ in
theorem small_𝕆 : algebraMap R (𝕆 R) β - 1 ∈ maximalIdeal _ := by simpa only [map_sub, map_one] using map_nonunit (algebraMap R (𝕆 R)) _ hβ

variable {E 𝒯}

theorem ser_val {A : Type} [NormedCommRing A] [NormedAlgebra C A] [CompleteSpace A] [IsUltrametricDist A] {ι : R →+* A} {z : C} (hz : ‖z - 1‖ < 1) (hι : IsPoint ι)
    (e : ι β = algebraMap C A z) {D : (edge E).𝔸 R →+* (E.𝔸 R)⟦X⟧} (h : Lifts (tay p G hβ) D) {c m a} (o : Bdry.Over c m a) {χ : Chars G C} (u : E.Conv ι c χ)
    (v : ∀ ν, (edge E).Conv ι c (χ.coprod ν)) : Ser p (fun x => (edge E).val ι a (χ.coprod (nu p (z + x)))) fun k => E.val ι ((D a).coeff k) χ := fun x l => by
  obtain ⟨b, o⟩ := o
  obtain ⟨M, q, q0, q1, le⟩ := Bdry.Conv.norm_term u
  obtain ⟨y, s⟩ : Summable fun i : ℕ × ℕ => x ^ i.1 • (E.t χ ^ (c * i.2 + m))⁻¹ • ev ι ((tay p G hβ (b i.2)).coeff i.1) χ :=
    (((summable_geometric_of_lt_one (norm_nonneg x) (l.trans_lt (rad p C).2)).mul_of_nonneg (summable_geometric_of_lt_one q0 q1) (pow_nonneg (norm_nonneg x))
      (pow_nonneg q0)).mul_left (M * (‖E.t χ‖ ^ m)⁻¹)).of_norm_bounded fun i => by grw [norm_smul, norm_pow, le m _ _ ((h.hasExp o i.1).1 i.2), mul_left_comm]
  have t : (edge E).t (χ.coprod (nu p (z + x))) = E.t χ := by simp [Edge.t, edge]
  obtain rfl := (Bdry.Conv.hasSum (v (nu p (z + x))) o).unique (((Equiv.prodComm ℕ ℕ).hasSum_iff.2 s).prod_fiberwise fun j => by
    rw [t]; exact ((ser_ev hz hι hβ e (b j) χ x l).const_smul (E.t χ ^ (c * j + m))⁻¹).congr_fun fun _ => smul_comm ..)
  exact s.prod_fiberwise fun k => (Bdry.Conv.hasSum u (h.hasExp o k)).const_smul (x ^ k)

theorem coprod_π (χ : Chars 𝒯.G C) (ν u) : χ.coprod ν ((more 𝒯).S.π u) = χ (𝒯.S.π u) := show χ _ * ν 1 = _ by rw [map_one, mul_one]; rfl

theorem coprod_hyp {T m} (χ) (h : χ ∈ hyp C 𝒯.S.π T m) (ν) : χ.coprod ν ∈ hyp C (more 𝒯).S.π T m := fun σ i => by
  rw [← h σ i, show (χ.coprod ν).comp (more 𝒯).S.π = χ.comp 𝒯.S.π from ContinuousMonoidHom.ext (coprod_π χ ν)]

theorem far_more {Q : _ → Prop} (h : ∀ᶠ y in farOn C 𝔈 (more 𝒯).S s b, Q y) : ∀ᶠ y in farOn C 𝔈 𝒯.S s b, ∀ ν, Q (y.1, y.2.coprod ν) := by
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] (PadicAlgCl p) C
  rw [farOn, Vec.Site.far, eventually_inf_principal, eventually_inf_principal, eventually_prod_iff] at h ⊢
  obtain ⟨P, a, P', n, h⟩ := h
  obtain ⟨c, n⟩ := (Edge.eventually_near _).1 n
  refine ⟨P, a, _, 𝒯.E.eventually_nearSet C c, fun {y} a {χ} m l w ν => h a (n _ ?_) (fun u k => (congrArg Units.val (coprod_π χ ν u)).trans (l u k)) w⟩
  rw [Edge.nearSet, Set.mem_setOf, show (edge 𝒯.E).t (χ.coprod ν) = 𝒯.E.t χ by simp [Edge.t, edge]]
  exact ⟨m.1, fun g i k => by simpa [show g.2 = 1 from i.2] using m.2 _ i.1 k⟩

theorem two_tay (E : Edge p G) {β : R⟦X⟧} (sm : β - 1 ∈ maximalIdeal _) (θ : Two (edge E) R) (k : ℕ) : ∃ θ' : Two E R, ∀ {B B' : Type} [CommRing B] [CommRing B'] [IsNoetherianRing B]
    (J : Ideal B) [IsAdicComplete J B] (φ : MC.𝕀 R G →+* B) (f : Two E R →+* B) (f' : Two (edge E) R →+* B') (g : B' →+* B⟦X⟧), (diagonalIdeal E R).map φ ≤ J →
    (∀ r, f (Two.of _ _ r) = φ r) → (∀ r, g (f' (Two.of _ _ r)) = (tay p G sm r).map φ) → (g (f' θ)).coeff k = f θ' := by
  obtain ⟨D, l⟩ := exists_lifts (I' := diagonalIdeal (edge E) R) (I := diagonalIdeal E R) (T' := elt (edge E) R) (T := elt E R) (tay_le E sm _ PowerSeries.C)
    (by rw [map_mul, map_mul, tay_alg]; exact congrArg _ (tay_of sm _))
  refine ⟨(D θ).coeff k, fun J _ φ f f' g le a b => ?_⟩
  have : g (f' θ) = _ := l.natural J f (g.comp f') le a b θ
  rw [this]; exact PowerSeries.coeff_map ..

variable [Algebra (Z2 p) R] (hφ : EF.Op.IsCont (maximalIdeal R) φ)
include hφ

set_option maxHeartbeats 1200000 in
theorem ext_tay {D : (edge 𝒯.E).𝔸 (𝕆 R) →+* (𝒯.E.𝔸 (𝕆 R))⟦X⟧} (h : Lifts (tay p 𝒯.G (small_𝕆 hβ)) D) {Θ} (x : (more 𝒯).Ext F s φ Θ) (k) :
    ∃ y : 𝒯.Ext F s φ ((tay p 𝒯.G (small_𝕆 hβ) Θ).coeff k), y.m.edge y.θ = (D (x.m.edge x.θ)).coeff k := by
  obtain ⟨u, hu⟩ : ∃ u, inl p _ _ u = x.u := (MC.supp_range_iff (.inl 𝒯.G 𝐙)).1 fun U q n => (x.supp U q n).imp fun g h => ⟨⟨g.1, Prod.ext rfl (Eq.symm h.1.2)⟩, h.2⟩
  obtain ⟨⟨m, θ, u', un, su, vec, eq⟩, e⟩ := ContinuationRules.ext_map (𝒯 := more 𝒯) (𝒯' := 𝒯) (π := .fst _ _) (fun _ => rfl) (fun _ => rfl) (.id R) ⟨x.m, 1, x.u, x.unit, x.supp, x.vec, rfl⟩ hφ (fun _ => rfl)
    (ContinuationRules.map_vec _ (fun _ => rfl) _ (fun _ => rfl) hφ)
  simp only [map_one] at e
  obtain rfl : θ = 1 := m.edge_injective 𝒯.d_eq (e.trans (map_one _).symm)
  obtain rfl : u = u' := by rw [← fst_inl (p := p) u, hu]; simpa [ContinuationRules.ch, show MC.𝕆.map (.id R) = .id _ by ext; simp] using eq
  have sm : PowerSeries.C β - 1 ∈ maximalIdeal _ := fun u => hβ (by simpa using u.map PowerSeries.constantCoeff)
  obtain ⟨θ, nat⟩ := two_tay 𝒯.E sm x.θ k
  have i (a) : tay p 𝒯.G (small_𝕆 hβ) (MC.inc R _ a) = (tay p 𝒯.G sm a).map (MC.inc R _) := tay_map sm _ _ (MC.𝕆.of_C β) a
  have t := Edge.iwasawa_hom_ext _ (PComplete.mem_maximalIdeal p _) (F := (inl p _ _).comp (tw R 𝒯.d)) (F' := (tw R (more 𝒯).d).comp (inl p _ 𝒯.G))
    (fun g => by simpa [tw_of] using onePow_mem R (𝒯.d g)) (by simp [tw_alg]) (by simp [tw_of])
  simp only [RingHom.comp_apply] at t
  replace t := tay_unique sm ((tay p 𝒯.G sm).comp (tw R (more 𝒯).d)) (tw R 𝒯.d) (fun a => by rw [RingHom.comp_apply, ← t, tay_inl])
    ((congrArg (tay p 𝒯.G sm) (by simp [var, tw_alg, tw_of])).trans (tay_var sm))
  have a (r) : tay p 𝒯.G (small_𝕆 hβ) (x.m.mc (Two.of _ _ r)) = (tay p 𝒯.G sm r).map ((MC.inc R _).comp (tw R 𝒯.d)) := by
    rw [Diag.mc_of (𝒯 := more 𝒯), i, PowerSeries.map_comp, RingHom.comp_apply, ← t, RingHom.comp_apply]
  have b (r) : D (x.m.edge (Two.of _ _ r)) = (tay p 𝒯.G sm r).map ((algebraMap _ _).comp (MC.inc R _)) := by
    rw [x.m.edge_of, h.eq, PowerSeries.map_comp, RingHom.comp_apply, ← i, MC.inc]
  replace a := nat (maximalIdeal (MC.𝔸 R 𝒯.G)) ((MC.inc R _).comp (tw R 𝒯.d)) m.mc x.m.mc (tay p 𝒯.G (small_𝕆 hβ)) (map_mc R 𝒯.d_eq) (Diag.mc_of m) a
  replace b := nat (𝒯.E.𝕀 (𝕆 R)) ((algebraMap _ _).comp (MC.inc R _)) m.edge x.m.edge D (map_edge 𝒯.E R).le m.edge_of b
  refine ⟨⟨m, θ, u, un, su, vec, ?_⟩, b.symm⟩
  conv_lhs => rw [x.eq, RingHom.map_mul, ← hu, tay_inl, PowerSeries.coeff_C_mul, a]

set_option maxHeartbeats 1200000 in
theorem continues_tay {x : BanachAlgebraPoint p R C} {ω Θ f} (h : (more 𝒯).Continues F s b φ ω Θ x f) {z : C} (hz : ‖z - 1‖ < 1) (e : x.baseRingHom₂ β = algebraMap C _ z) (k) :
    𝒯.Continues F s b φ ω ((tay p 𝒯.G (small_𝕆 hβ) Θ).coeff k) x fun χ => coef p (fun t => f (χ.coprod (nu p (z + t)))) k := by
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] (PadicAlgCl p) C
  obtain ⟨ε, α, t, ht, u, sc, co⟩ := h
  have sm := small_𝕆 hβ
  have pt := x.pt.point
  obtain ⟨D, h⟩ := exists_lifts (I' := (edge 𝒯.E).I _) (I := 𝒯.E.I _) (T' := (edge 𝒯.E).T _) (T := 𝒯.E.T _) (tay_le 𝒯.E sm _ (.id (𝕆 R))) (tay_of sm _)
  obtain ⟨y, hy⟩ := ext_tay hβ hφ h ε k
  have inv := congrArg ((more 𝒯).E.spec (algebraMap R (𝕆 R))) (Ring.inverse_mul_cancel _ u)
  rw [map_mul, map_one, ContinuationRules.spec_vec hφ] at inv
  generalize (more 𝒯).E.spec (algebraMap R (𝕆 R)) (Ring.inverse _) = l at sc co inv
  generalize ε.m.edge ε.θ = θ at co hy
  have down := ContinuationRules.isHom (𝒯 := more 𝒯) (𝒯' := 𝒯) (π := .fst _ _) (fun _ => rfl) fun _ => rfl
  have up := ContinuationRules.isHom (𝒯' := more 𝒯) (𝒯 := 𝒯) (π := .inl _ _) (fun _ => rfl) fun _ => rfl
  have c : EF.Op.IsCont (maximalIdeal _) (algebraMap R (𝕆 R) ∘ φ) := hφ.map _ (map_nonunit _)
  have hl : D l = .C (Edge.map down (.id (𝕆 R)) l) := by
    have a := congrArg D inv
    have b := congrArg (PowerSeries.C <| Edge.map down (.id (𝕆 R)) ·) inv
    have e₁ := ContinuationRules.map_vec (F := F) (s := s) (S := 𝒯.S) (S' := (more 𝒯).S) up (fun _ => rfl) (.id (𝕆 R)) (fun _ => rfl) c α
    have e₂ := ContinuationRules.map_vec (F := F) (s := s) (S' := 𝒯.S) (S := (more 𝒯).S) down (fun _ => rfl) (.id (𝕆 R)) (fun _ => rfl) c α
    rw [RingHom.coe_id, Function.id_comp] at e₁ e₂
    beta_reduce at b
    rw [map_mul, map_one, ← e₁, h.const (Edge.extends_map (h := up) (f := .id (𝕆 R))) fun a => by simpa [inl] using tay_inl (p := p) sm a] at a
    rw [map_mul, map_mul, map_one, map_one, e₂, mul_comm] at b
    exact left_inv_eq_right_inv a b
  replace hy : Edge.map down (.id (𝕆 R)) l * y.m.edge y.θ = (D (l * θ)).coeff k := by rw [hy, D.map_mul, hl, PowerSeries.coeff_C_mul]
  have ho (m l) := hol_coef hz pt sm e coprod_hyp (co.hol m l)
  obtain ⟨n, m, o⟩ := co.isOver
  replace u := u.map (Edge.map down (.id R))
  rw [ContinuationRules.map_vec (S' := 𝒯.S) down (fun _ => rfl) (.id R) (fun _ => rfl) hφ] at u
  refine ContinuationRules.continues_of hφ y ht u (ContinuationRules.cont_map (S' := 𝒯.S) pt down (fun _ => rfl) (.id (𝕆 R)) (fun _ => rfl) co sc c pt (.id C _) (fun _ => rfl) (.of_forall fun _ _ => rfl)).1
    ⟨fun m l => (ho m l).2 k, fun m l r lt => ?_, ?_, ?_⟩
  · obtain ⟨M, le⟩ := co.bdd m l r lt
    exact ⟨_, fun χ i => ((ho m l).1 χ i.1).le (fun _ _ => le _ ⟨coprod_hyp χ i.1 _, fun g j => by simpa [show g.2 = 1 from j.2] using i.2 _ j.1⟩) k⟩
  · rw [hy]; exact ⟨n, m, _, h.hasExp o.choose_spec k⟩
  have cv (𝒯 : Torus K) : ∀ᶠ y in farOn C 𝔈 𝒯.S s b, 𝒯.E.Conv x.ι n y.2 := ((𝒯.E.eventually_conv pt n).prod_inr _).filter_mono (inf_le_left.trans inf_le_left)
  filter_upwards [far_more co.value, cv 𝒯, far_more (cv (more 𝒯))] with w val u v
  have om (ν) : ev x.ι (ω.val • of (𝕆 R) ((more 𝒯).S.π t ^ N)) (w.2.coprod ν) = ev x.ι (ω.val • of (𝕆 R) (𝒯.S.π t ^ N)) w.2 := by
    rw [← algebraMap_smul (𝕆 R) ω.val, ← algebraMap_smul (𝕆 R) ω.val, Algebra.smul_def, Algebra.smul_def, ev_single, ev_single, map_pow, map_pow, coprod_π]
  have key (a : x.A) : Ser p (fun t => a * (edge 𝒯.E).val x.ι (l * θ) (w.2.coprod (nu p (z + t)))) fun k => a * 𝒯.E.val x.ι ((D (l * θ)).coeff k) w.2 := fun t le => by
    simpa only [mul_smul_comm] using (ser_val sm hz pt e h o u v t le).mul_left a
  simp only [val, om]; rw [(key _).eq, hy]; rfl

end ArtinAllFields.EF.An.MeasureTaylorSeries
