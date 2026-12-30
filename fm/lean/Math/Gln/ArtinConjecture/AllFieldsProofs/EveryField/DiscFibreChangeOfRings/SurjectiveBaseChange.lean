import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange.Chains
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.DiscFibreChangeOfRings.ProductBaseChange
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.DiscComplexOperators
open CategoryTheory MonoidalCategory ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.Sh.PatchedBaseChange
section
variable {p N : ℕ} [Fact p.Prime] {K R R' H W W' : Type} [Group H] [TopologicalSpace H] [Field K] [NumberField K] [CommRing R] [CommRing R'] {φ : R →+* R'}
  [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R' W']

theorem univ_change_lift {w : W →ₛₗ[φ] W'} {Ψ : OrdinaryCoefficientSystem N K R W} {Ψ' : OrdinaryCoefficientSystem N K R' W'} (v : Ψ.Valid) (v' : Ψ'.Valid) (h : IsChange w Ψ Ψ')
    (nl : ∀ s, ∀ a ∈ Ψ'.sub s, a ∈ Ψ'.null s → ∃ f ∈ Ψ.sub s, f ∈ Ψ.null s ∧ w ∘ f = a)
    (ex : ∀ s, IsFunctionBaseChange w (Ψ.sub s) (Ψ'.sub s)) : Univ (change w Ψ Ψ') := by
  choose c U e using fun s => (ex s).ex
  refine ⟨fun g => ?_, fun g g' k => LinearMap.congr_fun (Sys.hom_ext fun s _ f m =>
    (U s).ext (g ∘ₗ (Ψ'.isCo_of.lin s).lm) (g' ∘ₗ (Ψ'.isCo_of.lin s).lm) (fun f => ?_) ⟨f, m⟩)⟩
  swap
  · have := k (Ψ.of s f.1)
    rwa [h.of f.2, ← e] at this
  choose G hG using fun s => (U s).lift (g.comp (Ψ.isCo_of.lin s).lm)
  have ev {s f} (m : f ∈ Ψ.sub s) {x} (k : Subtype.val x = w ∘ f) : G s x = g (Ψ.of s f) := by
    rw [show x = c s ⟨f, m⟩ from Subtype.ext (by rw [k, e]), hG]; rfl
  have zero {s} (z : ∀ f, Ψ.of s f = 0) : ∀ x, G s x = 0 := (U s).ext (G s) 0 fun f => by simp [ev f.2 (e s f), z]
  have co : Ψ'.IsCo fun s f => if m : f ∈ Ψ'.sub s then G s ⟨f, m⟩ else 0 := by
    refine ⟨by simp [zero fun _ => Sys.of_nil], fun s => ⟨fun a m b m' => ?_, fun r a m => ?_⟩, fun s a m n => ?_, fun γ s a m m' => ?_⟩
    · rw [dif_pos m, dif_pos m', dif_pos (add_mem m m'), ← map_add]; rfl
    · rw [dif_pos m, dif_pos (Submodule.smul_mem _ r m), ← map_smul]; rfl
    · obtain ⟨f, fm, fn, rfl⟩ := nl s a m n
      rw [dif_pos m, ev fm rfl, Sys.of_null fn, map_zero]
    rw [dif_pos m, dif_pos m']
    refine (U s).ext (G _ ∘ₗ ((v'.lin γ).mk' _).restrict (v'.sub_act γ s)) (G s) (fun f => ?_) ⟨a, m⟩
    rw [ev f.2 (e s f), ← v.of_act γ f.2, h.act]
    exact ev (h.act ▸ v.sub_act γ s _ f.2) ((congrArg (Ψ'.ρ γ) (e s f)).trans (h.eqv γ _).symm)
  refine ⟨Ψ'.desc fun s f => if m : f ∈ Ψ'.sub s then G s ⟨f, m⟩ else 0, fun x => ?_⟩
  induction x using Sys.Ch.ind with
  | of s f m => rw [h.of m, co.desc_of (h.sub s f m), dif_pos (h.sub s f m), ev m rfl]
  | add x y a b => simp only [map_add, a, b]

variable (X : Side p K) {S : Set (Pl K)} {A : Set (Pos K)} {𝔅 : Set (GA K N × H × R)} {𝔅' : Set (GA K N × H × R')}

theorem cut_mem {V : Rep.{0} R H} {V' : Rep.{0} R' H} (un : ∀ b ∈ 𝔅, ∃ b' ∈ 𝔅', b'.1 = b.1 ∧ b'.2.1 = b.2.1 ∧ IsUnit b'.2.2)
    {f : GA K N → V} (hf : f ∈ coef S (cong p K N) (indSub 𝔅 V)) {x : GA K N → V'} (hx : x ∈ coef S (cong p K N) (indSub 𝔅' V')) :
    (fun a => if x a = 0 then 0 else f a) ∈ coef S (cong p K N) (indSub 𝔅 V) := by
  obtain ⟨h₁, h₂, h₃, C, hC, h₄⟩ := hf
  obtain ⟨x₁, x₂, x₃, -⟩ := hx
  refine ⟨fun y => ⟨fun b m g => ?_, ?_, ?_⟩, fun u m a => by simp [x₂ u m a, h₂ u m a], (h₃.and x₃).mono fun _ k a => by simp [k.1 a, k.2 a],
    C, hC, fun a k => by simp [h₄ a k]⟩
  · obtain ⟨b', m', e₁, e₂, hu⟩ := un b m
    have k' := (x₁ y).1 b' m' g
    simp only [e₁, e₂] at k'
    have k := (h₁ y).1 b m g
    simp only at k
    have iff : x (y * part S (g * b.1)) = 0 ↔ x (y * part S g) = 0 := by
      rw [← k', hu.smul_eq_zero]
      exact ⟨fun z => by rw [z, map_zero], fun z => by simpa using congrArg (V'.ρ b.2.1⁻¹) z⟩
    simp only [iff]
    split_ifs
    · simp
    · exact k
  · exact ((h₁ y).2.1.and (x₁ y).2.1).mono fun z k g => by
      have e₁ := k.1 g
      have e₂ := k.2 g
      simp only at e₁ e₂ ⊢
      rw [e₁, e₂]
  · obtain ⟨C, hC, k⟩ := (h₁ y).2.2
    exact ⟨C, hC, fun g m => by simp [k g m]⟩

variable (off : ∀ b, (part Sᶜ b, 1, 1) ∈ 𝔅) (off' : ∀ b, (part Sᶜ b, 1, 1) ∈ 𝔅')
include off off'

theorem exists_chains_surj (hφ : Function.Surjective φ) (hA : X.IsSupp S A) (un : ∀ b ∈ 𝔅, ∃ b' ∈ 𝔅', b'.1 = b.1 ∧ b'.2.1 = b.2.1 ∧ IsUnit b'.2.2)
    {V : Rep.{0} R H} {V' : Rep.{0} R' H} {w : V →ₛₗ[φ] V'} (h : IsInducedBaseChange (φ := φ) 𝔅 𝔅' V V' w) :
    ∃ m : SemilinearChainMap₂ φ ((chains X S 𝔅 A).obj V) ((chains X S 𝔅' A).obj V'), m.IsUniversalChainMap ∧
    (∀ T : Oper N R X S, m.IsCommutingSemilinearSquare m ((T.nat 𝔅 A).app V) (((T.push φ S).nat 𝔅' A).app V')) ∧ IsChange w (sysOf X S 𝔅 V A) (sysOf X S 𝔅' V' A) ∧
    Val X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ (change w (sysOf X S 𝔅 V A) (sysOf X S 𝔅' V' A)) m := by
  have k := isFunctionBaseChange_sum (w := w) QuotientGroup.mk (indSub 𝔅 V) _ (indSub 𝔅' V') _ h (ExactFreeChains.exists_lattices p V off) (ExactFreeChains.exists_lattices p V' off')
  have ch : IsChange w (sysOf X S 𝔅 V A) (sysOf X S 𝔅' V' A) :=
    ⟨rfl, fun _ _ => rfl, fun _ f m => k.mem m, fun _ f z => mem_vanish.2 fun a m => by simp [mem_vanish.1 z a m]⟩
  have nl : ∀ s, ∀ a ∈ (sysOf X S 𝔅' V' A).sub s, a ∈ (sysOf X S 𝔅' V' A).null s →
      ∃ f ∈ (sysOf X S 𝔅 V A).sub s, f ∈ (sysOf X S 𝔅 V A).null s ∧ w ∘ f = a := by
    intro s x m n
    obtain ⟨c, U, e⟩ := k.ex
    obtain ⟨⟨f, fm⟩, he⟩ := univ_surjective hφ U ⟨x, m⟩
    have hf : w ∘ f = x := (e ⟨f, fm⟩).symm.trans (congrArg Subtype.val he)
    refine ⟨_, cut_mem un fm m, mem_vanish.2 fun a al => by simp [mem_vanish.1 n a al], funext fun a => ?_⟩
    simp only [Function.comp_apply]
    split_ifs with z
    · rw [map_zero, z]
    · exact congrFun hf a
  obtain ⟨m, U, e⟩ := exists_sc X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ (ch.isHom X.valid_sys X.valid_sys) (univ_change_lift X.valid_sys X.valid_sys ch nl fun _ => k)
  exact ⟨m, U, sq_on X ⟨V, indSub 𝔅 V, A, hA⟩ ⟨V', indSub 𝔅' V', A, hA⟩ w ch m e, ch, e⟩


end
section
variable {p N : ℕ} [Fact p.Prime] {K R R' H : Type} [Group H] [TopologicalSpace H] [Field K] [NumberField K] [CommRing R] [CommRing R'] {φ : R →+* R'}

theorem exists_tot_eq {𝒞 𝒟 : Type*} [Category 𝒞] [Preadditive 𝒞] [Category 𝒟] [Preadditive 𝒟] {Φ : 𝒞 ⥤ ArtinAllFields.OperatorCalculus.Cx R} {Ψ : 𝒟 ⥤ ArtinAllFields.OperatorCalculus.Cx R'} [Φ.Additive] [Ψ.Additive]
    (V : CochainComplex 𝒞 ℤ) (V' : CochainComplex 𝒟 ℤ) (m : ∀ a, SemilinearChainMap₂ φ (Φ.obj (V.X a)) (Ψ.obj (V'.X a))) (U : ∀ a n, Univ ((m a).f n))
    (d : ∀ a b, (m a).IsCommutingSemilinearSquare (m b) (Φ.map (V.d a b)) (Ψ.map (V'.d a b))) : ∃ M : SemilinearChainMap₂ φ ((tot Φ).obj V) ((tot Ψ).obj V'), (∀ n, Univ (M.f n)) ∧
      ∀ n a b, a + b = n → ∀ y, M.f n ((totOf Φ V a b n).hom y) = (totOf Ψ V' a b n).hom ((m a).f b y) := by
  have (n : ℤ) : ∃ M : ((tot Φ).obj V).X n →ₛₗ[φ] ((tot Ψ).obj V').X n, ∀ a b, a + b = n → ∀ y,
      M ((totOf Φ V a b n).hom y) = (totOf Ψ V' a b n).hom ((m a).f b y) := by
    let _ := Module.compHom (((tot Ψ).obj V').X n) φ
    let g (a b) := (totOf Ψ V' a b n).hom.comp ((m a).f b)
    let F (a b) : (Φ.obj (V.X a)).X b ⟶ .of R (((tot Ψ).obj V').X n) := ModuleCat.ofHom ⟨(g a b).1, (g a b).2⟩
    exact ⟨⟨(totDesc Φ n F).hom.1, (totDesc Φ n F).hom.2⟩, fun a b h y => congr($(totOf_desc h F).hom y)⟩
  choose M e using this
  have ap {R : Type} [CommRing R] {A B C : ModuleCat.{0} R} {f : A ⟶ B} {g : B ⟶ C} {k} (h : f ≫ g = k) (y) : g.hom (f.hom y) = k.hom y := h ▸ rfl
  refine ⟨⟨M, fun i j v => ?_⟩, fun n => ⟨fun g => ?_, fun g g' k v => ?_⟩, e⟩
  swap
  · choose G k using fun a b => (U a b).lift (g.comp (totOf Φ V a b n).hom)
    refine ⟨(totDesc Ψ n fun a b => ModuleCat.ofHom (G a b)).hom, fun v => tot_induction v (fun a b h y => ?_) fun _ _ a b => by simp only [map_add, a, b]⟩
    rw [e n a b h, ap (totOf_desc h _)]; exact k a b y
  all_goals refine tot_induction v (fun a b h y => ?_) fun _ _ a b => by simp only [map_add, a, b]
  · by_cases r : i + 1 = j
    · rw [e i a b h, ap (totOf_d h rfl rfl r), ap (totOf_d h rfl rfl r)]
      simp [Units.smul_def, e j (a + 1) b (by omega), e j a (b + 1) (by omega), d a _ b, SemilinearChainMap₂.d]
    · simp [((tot Φ).obj V).shape i j r, ((tot Ψ).obj V').shape i j r]
  · exact (U a b).ext (g ∘ₗ (totOf Ψ V' a b n).hom) (g' ∘ₗ (totOf Ψ V' a b n).hom) (fun y => by simp only [LinearMap.comp_apply, ← e n a b h]; exact k _) y

theorem sq_tot {𝒞 𝒟 : Type*} [Category 𝒞] [Preadditive 𝒞] [Category 𝒟] [Preadditive 𝒟] {Φ Φ₁ : 𝒞 ⥤ ArtinAllFields.OperatorCalculus.Cx R} {Ψ Ψ₁ : 𝒟 ⥤ ArtinAllFields.OperatorCalculus.Cx R'}
    [Φ.Additive] [Ψ.Additive] [Φ₁.Additive] [Ψ₁.Additive] {V : CochainComplex 𝒞 ℤ} {V' : CochainComplex 𝒟 ℤ}
    {m : ∀ a, SemilinearChainMap₂ φ (Φ.obj (V.X a)) (Ψ.obj (V'.X a))} {m₁ : ∀ a, SemilinearChainMap₂ φ (Φ₁.obj (V.X a)) (Ψ₁.obj (V'.X a))}
    {M : SemilinearChainMap₂ φ ((tot Φ).obj V) ((tot Ψ).obj V')} {M₁ : SemilinearChainMap₂ φ ((tot Φ₁).obj V) ((tot Ψ₁).obj V')}
    (e : ∀ n a b, a + b = n → ∀ y, M.f n ((totOf Φ V a b n).hom y) = (totOf Ψ V' a b n).hom ((m a).f b y))
    (e₁ : ∀ n a b, a + b = n → ∀ y, M₁.f n ((totOf Φ₁ V a b n).hom y) = (totOf Ψ₁ V' a b n).hom ((m₁ a).f b y))
    (T : Φ ⟶ Φ₁) (T' : Ψ ⟶ Ψ₁) (h : ∀ a, (m a).IsCommutingSemilinearSquare (m₁ a) (T.app _) (T'.app _)) : M.IsCommutingSemilinearSquare M₁ ((totMap T).app V) ((totMap T').app V') := by
  have ap {R : Type} [CommRing R] {A B C : ModuleCat.{0} R} {f : A ⟶ B} {g : B ⟶ C} {k} (h : f ≫ g = k) (y) : g.hom (f.hom y) = k.hom y := h ▸ rfl
  intro n v
  refine tot_induction v (fun a b q y => ?_) fun _ _ a b => by simp only [map_add, a, b]
  simp [e n a b q, ap (totOf_totMap _), e₁ n a b q, h a b]

variable (X : Side p K) {S : Set (Pl K)} {𝔅 : Set (GA K N × H × R)} {𝔅' : Set (GA K N × H × R')}

theorem exists_stage (hφ : Function.Surjective φ) (off : ∀ b, (part Sᶜ b, 1, 1) ∈ 𝔅) (off' : ∀ b, (part Sᶜ b, 1, 1) ∈ 𝔅')
    (un : ∀ b ∈ 𝔅, ∃ b' ∈ 𝔅', b'.1 = b.1 ∧ b'.2.1 = b.2.1 ∧ IsUnit b'.2.2) {J : Type*} (A : J → Set (Pos K)) (hA : ∀ j, X.IsSupp S (A j))
    {V : RepCochainComplex R H} {V' : RepCochainComplex R' H} (b : ComplexBaseChangeData φ V V') (h : ∀ a, IsInducedBaseChange 𝔅 𝔅' _ _ (b.η a).f) :
    ∃ M : ∀ j, SemilinearChainMap₂ φ ((tot (chains X S 𝔅 (A j))).obj V) ((tot (chains X S 𝔅' (A j))).obj V'), (∀ j n, Univ ((M j).f n)) ∧
      (∀ j (T : Oper N R X S), (M j).IsCommutingSemilinearSquare (M j) ((totMap (T.nat 𝔅 (A j))).app V) ((totMap ((T.push φ S).nat 𝔅' (A j))).app V')) ∧
      ∀ j l (le : A l ⊆ A j), (M j).IsCommutingSemilinearSquare (M l) ((totMap (chainsRestrict X S 𝔅 le)).app V) ((totMap (chainsRestrict X S 𝔅' le)).app V') := by
  choose m U op ch e using fun j a => exists_chains_surj X (A := A j) off off' hφ (hA j) un (h a)
  have key {j l} (le : A l ⊆ A j) (i k) (g : V.X i ⟶ V.X k) (g' : V'.X i ⟶ V'.X k) (q : ∀ v, (b.η k).f (g.hom v) = g'.hom ((b.η i).f v)) :
      (m j i).IsCommutingSemilinearSquare (m l k) (chMap X S 𝔅 g le) (chMap X S 𝔅' g' le) := by
    have G := isMap_sysOf X S 𝔅 g le
    have G' := isMap_sysOf X S 𝔅' g' le
    refine (e j i).sq (e l k) (isHom_sysOf X S 𝔅 g le) (isHom_sysOf X S 𝔅' g' le) fun x => ?_
    induction x using ArtinAllFields.Ch.Sys.Ch.ind' with
    | zero => simp only [map_zero]
    | add x y a b => simp only [map_add, a, b]
    | of s ne f mf =>
      rw [(ch j i).of mf, G.map_of mf, G'.map_of ((ch j i).sub s f mf), (ch l k).of (G.sub s ne f mf)]
      exact congrArg _ (funext fun a => (q (f a)).symm)
  choose M UM eM using fun j => exists_tot_eq V V' (m j) (fun a => (U j a).univ) fun i k => key le_rfl i k _ _ (b.d i k)
  exact ⟨M, UM, fun j T => sq_tot (eM j) (eM j) _ _ fun a => op j a T,
    fun j l le => sq_tot (eM j) (eM l) _ _ fun a => key le a a (𝟙 _) (𝟙 _) fun _ => rfl⟩

end
end ArtinAllFieldsProofs.DiscComplexOperators
end
