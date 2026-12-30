import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Classical.LocallyAlgebraic
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Classical.Denominators
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Measure.PairOnMonomials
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

variable (E) in
theorem hom_id : E.IsHom E (.id G) := (show ∃ h : E.IsHom E (.id G), E.spec (.id (Z2 p)) = Edge.map h (.id _) from ⟨_, rfl⟩).1

theorem map_alg {π} (h : E.IsHom E' π) (j : Λ →+* Λ') [IsLocalHom j] (a) : Edge.map h j (algebraMap Λ _ a) = algebraMap Λ' _ (j a) := by
  simp only [IsScalarTower.algebraMap_apply Λ (Iwasawa Λ G) (E.𝔸 Λ), Edge.map_algebraMap]
  simp [← IsScalarTower.algebraMap_apply]

theorem cont_alg {X : Type} [TopologicalSpace X] {f : X → Λ} (h : IsCont (maximalIdeal Λ) f) : IsCont (E.𝕀 Λ) fun x => algebraMap Λ _ (f x) :=
  h.map _ fun _ m => Ideal.mem_map_of_mem (algebraMap _ (E.𝔸 Λ)) (E.algebraMap_mem_I m)

variable (Λ) in
def μ : lat K Λ 𝒱 →ₗ[Λ] Pole p (F.Idx N) → E.𝔸 Λ where
  toFun f := mu F s S Λ (algebraMap Λ _ ∘ f.1)
  map_add' f g := (congrArg _ (funext fun _ => map_add ..)).trans (mu_add (cont_alg (cont_lat f.2)) (cont_alg (cont_lat g.2)))
  map_smul' c f := ((congrArg _ (funext fun x => map_mul (algebraMap Λ (E.𝔸 Λ)) c (f.1 x))).trans (mu_smul (cont_alg (cont_lat f.2)) _)).trans
    (funext fun _ => (Algebra.smul_def ..).symm)

section
variable (α β : Pole p (F.Idx N)) {Ω Ω' : GL (Fin N) K × GL (Fin N) K → Λ} (h : IsCont (maximalIdeal Λ) Ω)

variable (Ω) in
def m₂ : E.𝔸 Λ := mu₂ F S s (algebraMap Λ _ ∘ Ω) α β

theorem m₂_mul (f g : lat K Λ 𝒱) : m₂ F s S α β (fun k => f.1 k.1 * g.1 k.2) = μ F 𝒱 s Λ S f α * μ F 𝒱 (!s) Λ S g β := by
  simp only [m₂, mu₂, comp_apply, map_mul, mu, EF.Op.adic_const_mul (isInt_mu β).dist (cont_alg (cont_lat g.2))]
  exact EF.Op.adic_mul_const (isInt_mu α).dist (cont_alg (cont_lat f.2)) _

include h

theorem cont_inner : IsCont (E.𝕀 Λ) fun k => mu F (!s) S Λ (fun k' => algebraMap Λ _ (Ω (k, k'))) β :=
  (EF.Op.isCont_adic (isInt_mu (s := !s) (S := S) (Λ := Λ) β).dist (cont_alg (E := E) h) :)

theorem m₂_add (k : IsCont (maximalIdeal Λ) Ω') : m₂ F s S α β (Ω + Ω') = m₂ F s S α β Ω + m₂ F s S α β Ω' := by
  simp only [m₂, mu₂, comp_apply, Pi.add_apply, map_add, mu, EF.Op.adic_add (isInt_mu β).dist (cont_alg (h.right _)) (cont_alg (k.right _))]
  exact (congrFun (mu_add (F := F) (s := s) (S := S) (cont_inner F s S β h) (cont_inner F s S β k)) α :)

theorem m₂_smul (c : Λ) : m₂ F s S α β (c • Ω) = algebraMap Λ _ c * m₂ F s S α β Ω := by
  simp only [m₂, mu₂, comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, mu, EF.Op.adic_const_mul (isInt_mu β).dist (cont_alg (h.right _))]
  exact (congrFun (mu_smul (F := F) (s := s) (S := S) (cont_inner F s S β h) (algebraMap Λ _ c)) α :)

theorem m₂_map (j : Λ →+* Λ') [IsLocalHom j] (hj : ∀ z : Z2 p, j (algebraMap _ Λ z) = algebraMap _ Λ' z) :
    m₂ F s S α β (j ∘ Ω) = E.spec j (m₂ F s S α β Ω) := by
  have M {f} (h : IsCont (E.𝕀 Λ) f) (s) (α : Pole p (F.Idx N)) : E.spec j (mu F s S Λ f α) = mu F s S Λ' (fun x => E.spec j (f x)) α :=
    (isInt_mu α).map h (isInt_mu α) _ (fun _ => (E.spec_mem_iff j).2) fun U _ => EF.Op.meas_map F s S Λ S (hom_id E) j (fun _ _ => rfl) hj (fun _ _ => rfl) α
  refine ((M (cont_inner F s S β h) s α).trans (congrArg (mu F s S Λ' · α) (funext fun k => ?_))).symm
  exact (M (cont_alg (h.right k)) _ β).trans (congrArg (mu F (!s) S Λ' · β) (funext fun _ => E.spec_algebraMap j _))
end

attribute [local irreducible] m₂ T2

theorem choice {X Y : Type} [Nonempty Y] {l : Filter X} {r : X → Y → Prop} (h : ∀ᶠ x in l, ∃ y, r x y) : ∃ f : X → Y, ∀ᶠ x in l, r x (f x) :=
  ⟨fun x => Classical.epsilon (r x), h.mono fun _ => Classical.epsilon_spec⟩

def fil : Filter (Pt K × Chars G ℂ_[p]) := S.far 𝔈 ℂ_[p] ⊓ 𝓟 {y | y.1.η = 1 ∧ (∀ s, F.PosOn s 𝒱 y.1.χ) ∧ ∀ σ, integerWeights y.1.χ σ = 1 - 𝒱.low}

variable {ι : Λ →+* ℂ_[p]} {x x' : E.𝔸 Λ} {v v' : Pt K × Chars G ℂ_[p] → ℂ_[p]}

variable (ι x v) in
def Has : Prop := x.IsOver ∧ ∀ᶠ y in fil F 𝒱 S, E.val ι x y.2 = v y

variable {F 𝒱 S}

theorem of_near {P : Chars G ℂ_[p] → Prop} (h : ∀ᶠ χ in E.near ℂ_[p], P χ) : ∀ᶠ y in fil F 𝒱 S, P y.2 := (S.of_near h).filter_mono inf_le_left
theorem ev_fil : ∀ᶠ y in fil F 𝒱 S, y.1.η = 1 ∧ (∀ s, F.PosOn s 𝒱 y.1.χ) ∧ ∀ σ, integerWeights y.1.χ σ = 1 - 𝒱.low := mem_inf_of_right (mem_principal_self _)

variable (hι : IsPoint ι)
include hι

theorem Has.add (h : Has F 𝒱 S ι x v) (k : Has F 𝒱 S ι x' v') : Has F 𝒱 S ι (x + x') (v + v') :=
  ⟨h.1.add k.1, by filter_upwards [h.2, k.2, of_near (E.val_add hι h.1 k.1)] with y a b c; rw [c, a, b]; rfl⟩

theorem Has.mul (h : Has F 𝒱 S ι x v) (k : Has F 𝒱 S ι x' v') : Has F 𝒱 S ι (x * x') (v * v') :=
  ⟨h.1.mul k.1, by filter_upwards [h.2, k.2, of_near (E.val_mul hι h.1 k.1)] with y a b c; rw [c, a, b]; rfl⟩

theorem Has.smul (h : Has F 𝒱 S ι x v) (c : Λ) : Has F 𝒱 S ι (algebraMap Λ _ c * x) (ι c • v) := by
  rw [IsScalarTower.algebraMap_apply Λ (Iwasawa Λ G)]
  exact Has.mul (v := fun _ => ι c) hι ⟨Bdry.isOver_algebraMap _, (of_near (E.val_algebraMap hι)).mono fun y e => (e _).trans (ev_algebraMap (p := p) ..)⟩ h

variable (inj : Injective ι) (hS : S.IsUniv)
include inj hS

theorem Has.eq (h : Has F 𝒱 S ι x v) (k : Has F 𝒱 S ι x' v') (e : v =ᶠ[fil F 𝒱 S] v') : x = x' := by
  obtain ⟨δ, hδ⟩ := hS.exists_character_weights_eq fun _ => 1 - 𝒱.low
  obtain ⟨z, l⟩ := hS.exists_tendsto 𝔈
  have : ∀ᶠ y in fil F 𝒱 S, E.val ι (x - x') y.2 = 0 := by
    filter_upwards [h.2, k.2, of_near (E.val_sub hι h.1 k.1), e] with y a b c e; rw [c, a, b, e, sub_self]
  refine sub_eq_zero.1 <| E.eq_zero hι z inj (h.1.sub k.1) δ fun ξ k => (tendsto_id.const_mul_atTop' two_pos).frequently
    ((eventually_inf_principal.1 ((l (δ * ξ)).eventually (eventually_inf_principal.1 this))).mono fun n a => ?_).frequently
  have w := hδ ξ k z (2 * n)
  exact a w.1 ⟨rfl, fun _ => ⟨w.1, by simp [w.2]⟩, congrFun w.2⟩

variable [HasQuad K] (hz : ∀ z, ι (algebraMap _ Λ z) = inc z) (j : NormalClosureIntegers K →+* Λ) [IsLocalHom j] (hj : ι.comp j = algebraMap _ _)
include hz hj

theorem exists_ratio (h : ℕ) : ∃ u, ∀ α β, ∀ f ∈ boxed F 𝒱 h, ∃ Ω, ι ∘ Ω = f ∧ IsCont (maximalIdeal Λ) Ω ∧
    ∃ v, Has F 𝒱 S ι (m₂ F s S α β Ω) (u * v) ∧ ∀ᶠ y : Pt K × Chars G ℂ_[p] in fil F 𝒱 S, T2 F s y.1 α β (v y) f := by
  obtain ⟨u, val⟩ := choice ((ev_fil (F := F) (𝒱 := 𝒱) (S := S)).mono (fun _ => And.left) |>.mp ((pair_value N F s hS h).filter_mono inf_le_left))
  use fun y => u y (∑ _ : Emb p K, ((∑ i, 𝒱.hw i : ℕ) - N * -𝒱.shift))
  rintro α β _ ⟨W, (b : IsBox F h W), _, ⟨m, g, hg, rfl, deg⟩, rfl⟩
  obtain ⟨Ω, e⟩ : ∃ Ω : _ → NormalClosureIntegers K, algebraMap _ ℂ_[p] ∘ Ω = W.indicator fun k => monom m (fun _ => -𝒱.shift) (k.1 * g * k.2) := by
    have (k : GL (Fin N) K × GL (Fin N) K) : W.indicator (fun k => monom m (fun _ => -𝒱.shift) (k.1 * g * k.2)) k ∈ (algebraMap (NormalClosureIntegers K) ℂ_[p]).range := by
      by_cases w : k ∈ W
      · rw [Set.indicator_of_mem w]; exact monom_mem ((OverconvergentVectorExistence.compactSubgroupGL K N).mul_mem ((OverconvergentVectorExistence.compactSubgroupGL K N).mul_mem (b.le w).1 hg) (b.le w).2) ..
      · rw [Set.indicator_of_notMem w]; exact zero_mem _
    choose Ω e using this
    exact ⟨Ω, funext e⟩
  have c := cont_of (f := Ω) (algebraMap _ ℂ_[p]) (fun a b h => NormalClosureIntegers.dvd_iff.2 (by simpa only [WeightCharacter.norm_alg] using h))
    (e ▸ (box_clopen b).continuous_indicator ((continuous_monom ..).comp (by fun_prop))) (e ▸ box_compact b)
  have o := ((pair_over N F s hS h).choose_spec Ω ⟨W, m, _, g, hg, b, e⟩ α β).isOver
  obtain ⟨v, t⟩ : ∃ v : Pt K × Chars G ℂ_[p] → ℂ_[p], ∀ᶠ y : Pt K × Chars G ℂ_[p] in fil F 𝒱 S, T2 F s y.1 α β (v y) (algebraMap _ ℂ_[p] ∘ Ω) :=
    choice (r := fun (y : Pt K × Chars G ℂ_[p]) a => T2 F s y.1 α β a (algebraMap _ ℂ_[p] ∘ Ω)) <| ev_fil.mono fun y k =>
      (T2.monom (F := F) (s := s) (Ω := W.indicator 1) (D := fun _ => -𝒱.shift) (k.2.1 s).1 (fun σ => by simp only [k.2.2, Weight.shift]; omega)
        ⟨(LocallyConstant.indicator 1 (box_clopen b)).2, box_compact b⟩ m g α β).imp fun _ t => t.congr fun k => by rw [e]; by_cases w : k ∈ W <;> simp [w]
  rw [← e]
  refine ⟨j ∘ Ω, hj ▸ rfl, c.map j (map_nonunit j), v, ?_, t⟩
  rw [m₂_map F s S α β c j fun z => inj (by rw [hz, ← ι.comp_apply, hj, alg_Z2]), m₂]
  refine ⟨Edge.isOver_map j _ o, ?_⟩
  filter_upwards [val, t, ev_fil, of_near (E.val_spec hι j o)] with y val t k sp
  rw [sp, hj, val W m _ g hg b (fun σ => by simp only [k.2.2, Weight.shift]; omega) Ω e, Pi.mul_apply, ← t.eq]
  simp only [← Nat.cast_sum, deg, comp_apply]

theorem exists_ratio' (h : ℕ) : ∃ u : Pt K × Chars G ℂ_[p] → ℂ_[p], ∀ α β (Ω : GL (Fin N) K × GL (Fin N) K → Λ),
    ι ∘ Ω ∈ Submodule.span ℂ_[p] (boxed F 𝒱 h) → ∃ c : Λ, c ≠ 0 ∧ IsCont (maximalIdeal Λ) (c • Ω) ∧
    ∃ v, Has F 𝒱 S ι (m₂ F s S α β (c • Ω)) (u * v) ∧ ∀ᶠ y : Pt K × Chars G ℂ_[p] in fil F 𝒱 S, T2 F s y.1 α β (v y) (ι ∘ (c • Ω)) := by
  refine (exists_ratio (F := F) (𝒱 := 𝒱) s hι inj hS hz j hj h).imp fun u H α β => ?_
  refine clear_den (B := boxed F 𝒱 h) inj (P := fun Ω : GL (Fin N) K × GL (Fin N) K → Λ => IsCont (maximalIdeal Λ) Ω ∧
    ∃ v : Pt K × Chars G ℂ_[p] → ℂ_[p], Has F 𝒱 S ι (m₂ F s S α β Ω) (u * v) ∧
    ∀ᶠ y : Pt K × Chars G ℂ_[p] in fil F 𝒱 S, T2 F s y.1 α β (v y) (ι ∘ Ω)) ?_ ?_ ?_ fun f m => ?_
  · refine ⟨.zero, 0, ?_, .of_forall fun _ => T2.zero.congr fun _ => ι.map_zero.symm⟩
    rw [← zero_smul Λ (0 : GL (Fin N) K × GL (Fin N) K → Λ), m₂_smul (Ω := 0) F s S α β .zero, map_zero, zero_mul, mul_zero]
    exact ⟨⟨0, 0, Bdry.over_zero⟩, of_near (E.val_zero hι)⟩
  · rintro _ _ ⟨c, v, h, t⟩ ⟨c', v', h', t'⟩
    exact ⟨c.add c', v + v', by rw [m₂_add F s S α β c c', mul_add]; exact h.add hι h', (t.and t').mono fun _ t => by rw [Pi.add_apply, map_comp_add]; exact t.1.add t.2⟩
  · rintro a _ ⟨c, v, h, t⟩
    exact ⟨c.const_mul a, ι a • v, by rw [m₂_smul F s S α β c, mul_smul_comm]; exact h.smul hι a, t.mono fun _ t => by
      rw [Pi.smul_apply, smul_eq_mul]; exact (t.smul (ι a)).congr fun _ => (ι.map_mul ..).symm⟩
  · obtain ⟨Ω, rfl, k⟩ := H α β f m; exact ⟨Ω, k, rfl⟩

theorem cross (V : Vectors F 𝒱) {ϰ} {f g e : lat K Λ 𝒱} (nf : HasNebentypus₂ F 𝒱 ϰ f) (ng : HasNebentypus₂ F 𝒱 ϰ g) (ne : HasNebentypus₂ F 𝒱 ϰ e) (unit : IsUnit (e.1 1)) (α β) :
    μ F 𝒱 s Λ S f α * V.a S Λ s g β = V.a S Λ s f α * μ F 𝒱 s Λ S g β := by
  have := inj.isDomain ι
  obtain ⟨γ, unit⟩ : ∃ γ, IsUnit (μ F 𝒱 (!s) Λ S e γ) := mu_unit (cont_lat e.2) (supp_lat e.2) unit
  obtain ⟨Ψ, n', e'⟩ := ne.coef hz
  choose u H using exists_ratio' (F := F) (𝒱 := 𝒱) s hι inj hS hz j hj
  have key {f} (nf : HasNebentypus₂ F 𝒱 ϰ f) (α) : ∀ᶠ h in atTop, ∃ c ≠ 0, ∃ v, Has F 𝒱 S ι (V.a S Λ s f α) v ∧
      Has F 𝒱 S ι (c • μ F 𝒱 s Λ S f α * μ F 𝒱 (!s) Λ S e γ) fun y => u h y *
        (ι c * (dilate (y.1.n / 2 : ℕ) (tf F 𝒱 (!s) y.1.χ Ψ) γ * (V.u s ((Units.map ι.toMonoidHom).comp ϰ) y.1.n y.1.χ * v y))) := by
    obtain ⟨Φ, n, eq⟩ := nf.coef hz
    filter_upwards [mul_mem 𝒱 n n'] with h m
    obtain ⟨c, c0, -, v, k, t⟩ := H h α γ (fun k => f.1 k.1 * e.1 k.2) (by simpa only [← eq, ← e', comp_def, map_mul] using m)
    rw [show (c • fun k : _ × _ => f.1 k.1 * e.1 k.2) = fun k => (c • f).1 k.1 * e.1 k.2 from funext fun _ => (mul_assoc ..).symm, m₂_mul, map_smul, Pi.smul_apply] at k
    obtain ⟨_, ⟨_, o⟩, -⟩ := (V.isVectors S Λ).null s f
    refine ⟨c, c0, _, ⟨(o α).isOver, .of_forall fun _ => rfl⟩, k.1, ?_⟩
    filter_upwards [k.2, t, ev_fil, mem_inf_of_left ((V.isVectors S Λ).value s f ℂ_[p] ι hι hz _ Unit 1 (fun _ => Φ) (fun _ => n.cc) (fun _ => n.eq)
      (by simp [← eq]))] with y k t w val
    replace val := val (w.2.1 s) α
    simp only [Fintype.sum_unique, Pi.one_apply, smul_eq_mul, mul_one] at val
    rw [k, ← val, Pi.mul_apply, ← t.eq]
    exact congrArg _ (T2.eq ((((T1.coef (w.2.1 s).1 (fun σ _ => (w.2.2 σ).ge) n.cc α).mul (T1.coef (w.2.1 s).1 (fun σ _ => (w.2.2 σ).ge) n'.cc γ)).smul (ι c)).congr
      (by simp [← eq, ← e'])))
  obtain ⟨h, ⟨c, c0, v, a, m⟩, c', c0', v', a', m'⟩ := ((key nf α).and (key ng β)).exists
  have := ((m.mul hι a').smul hι c').eq hι inj hS ((m'.mul hι a).smul hι c) (.of_forall fun y => by simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; ring)
  refine smul_right_injective _ (mul_ne_zero c0 c0') (unit.mul_left_cancel ?_)
  simp only [Algebra.smul_def, map_mul] at this ⊢
  linear_combination this

end ArtinAllFields.EF.An.ClassicalWeights
