import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.MiddleSystem
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.MiddleZeta
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Op.Bd
open Matrix Ch ArtinAllFields.Cx Lc Md
open Zeta (inc)
export ArtinAllFields.EF.Sh.Face (IsParTrace cellFr)
variable {p n n' N : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  (X : Side p K) (S : Set (Pl K)) (b : Bool)

variable (n n' R) in
structure Hyp where
  W : Type
  [group : AddCommGroup W]
  [module : Module R W]
  π : Submodule R (GA K (n + n') → W)
  σ : Submodule R (LA n n' K → W)
  (A₀ A₁ A : Set (Pos K))
  T : List (GA K (n + n')) → Set (supportedOnPlaces (Fin n × Fin n') (X.cellPlaces S b)) → ℤ_[p]

attribute [instance] Hyp.group Hyp.module

def endSys (𝒮 : Submodule R (GA K N → W)) (A₀ A₁ : Set (Pos K)) (F : CoordSubspace K N) : Sys R (par F) (SubspaceFlagVertex K N) (GA K N → W) :=
  { (X.sys 𝒮 A₁).res Subtype.val with sub := fun s => if Shares s F then 𝒮 ⊓ vanish R W {a | X.Allows A₀ F a} else ⊥ }

def Shapiro (𝒮 : Submodule R (GA K N → W)) (A₀ A₁ : Set (Pos K)) (F : CoordSubspace K N) : Prop := (endSys X 𝒮 A₀ A₁ F).Valid ∧
  (endSys X 𝒮 A₀ A₁ F).IsMap (X.rel 𝒮 A₀ A₁) Subtype.val id id ∧ Function.Bijective ((endSys X 𝒮 A₀ A₁ F).map (X.rel 𝒮 A₀ A₁) id id)

variable {X S b} (H : Hyp n n' R X S b) (S' : Set (Pl K))

theorem cellWt_eq (m : LA n n' K) : cellWt R X S b m = eps p (if b then X.P ∪ Sᶜ else X.P) R (X.cls m.2 ^ n / X.cls m.1 ^ n') := rfl

abbrev FaceEndSystem := endSys X (coef S (cong p K _) H.π) H.A₀ H.A₁ (endSub n n' K b)
abbrev Hyp.edge := X.rel (coef S (cong p K _) H.π) H.A₀ H.A₁
protected abbrev Hyp.FaceMiddleSystem := Bd.MiddleSystem X S' b (lcoef p S H.σ) H.A

protected structure Hyp.Ok : Prop extends Bd.Ok R X S S' H.A where
  supp₀ : X.IsSupp S H.A₀
  supp₁ : X.IsSupp S H.A₁
  shapiro : Shapiro X (coef S (cong p K _) H.π) H.A₀ H.A₁ (endSub n n' K b)
  fibres : Fibres n n' X b H.A H.A₁
  trace : IsParTrace X S b H.T
  onCell : ∀ f ∈ (FaceEndSystem H).sub [], (fun z => cellWt R X S b z.1 • f (cell X b z.2.1 z.1)) ∈ schwartzTensor (supportedOnPlaces (Fin n × Fin n') (X.cellPlaces S b)) (lcoef p S H.σ)
  flat : ∀ f ∈ (FaceEndSystem H).sub [], ∀ w m, f (cell X b (idem (X.cellPlaces S b) • w) m) = f (cell X b w m)

variable {H S'} [NeZero n] [NeZero n']

theorem mem_end {s f} (sh : Shares s (endSub n n' K b) := by simp [Shares]) : f ∈ (FaceEndSystem H).sub s ↔ f ∈ coef S (cong p K _) H.π ∧
    ∀ a, X.Allows H.A₀ (endSub n n' K b) a → f a = 0 := by simp [FaceEndSystem, endSys, sh]

namespace Hyp.Ok
variable (h : H.Ok S') {χ : Kˣ →* R} {c : Ker (n + n') (n + n') K R} {la : (Af K)ˣ → R}
include h

theorem isPar_end : IsPar X S' H.A₁ (FaceEndSystem H) := by
  refine ⟨h.lev, h.nil, h.isSupp h.supp₁, h.shapiro.1, rfl, rfl, fun s => by rw [show (FaceEndSystem H).sub [] = _ from if_pos shares_nil]; rfl, fun _ _ _ _ _ => .rfl, ?_, ?_, ⊤, le_top, ?_⟩ <;>
    simp only [mem_end shares_nil] <;> rintro f ⟨m, z⟩
  · refine fun t ht => ⟨coef_translate m t, fun a al => z _ (al.imp_right (.imp_right fun al => h.supp₀ _ al _ fun v hv => ?_))⟩
    rw [X.pos_stable (y := t.val) (a₁ := a) (a₂ := t * a) (F := (endSub n n' K b, endSub n n' K b)) (fun v _ i j _ => ?_)
      (fun v _ => val_mem_tri.2 ht v trivial) h.low hv]
    · simp
    rw [Matrix.mul_assoc, ← Units.val_mul, Units.inv_mul]; simp [one_apply, Fin.val_inj]
  · exact fun x => ⟨onLat_mem_coef h.le m x, fun a al => by simp [onLat_apply, z a al]⟩
  · rw [BorelIwasawa.coef_enlarge h.le (isLv_congruence_group (p := p))] at m
    exact ⟨f, coef_mono le_rfl le_top m, by simp⟩

theorem zeta_eq (Z : IsZeta X S' χ c la) : X.zeta S' c la H.edge ∘ₗ inc (FaceEndSystem H) _ = inc (FaceEndSystem H) _ ∘ₗ parZeta X S' b c la _ := by
  obtain ⟨-, I, -⟩ := h.shapiro
  have P := h.isPar_end
  have co := I.isCo (Sys.isCo_of _)
  have e := BorelIwasawa.coef_enlarge (π := H.π) h.le (isLv_congruence_group (p := p))
  have ord : X.IsPair' S' S' (cong p K _) (cong p K _) H.edge H.edge := by rw [Hyp.edge, e]; exact .rel _ _ _ (h.isSupp h.supp₀) (h.isSupp h.supp₁)
  refine .trans (Sys.hom_ext fun s ne f m => ?_) (P.desc_eq Z.cls (par_cochain Z.ker.1) co)
  obtain rfl | ⟨sh, -⟩ := P.mem_sub.1 m
  · simp only [Sys.of_zero, map_zero]
  rw [(P.isCo Z.cls (par_cochain Z.ker.1) co).desc_of m, LinearMap.comp_apply, I.map_of m]
  refine (Z.toZ'.of ord (I.sub s ne f m)).trans ?_
  simp only [List.map_id, id]
  exact zetaCo_eq Z (e.le ((mem_end sh).1 m).1) sh (fun _ => Sys.of_nil) (fun _ => Sys.of_zero) (of_act (BorelIwasawa.valid_rel X))

end ArtinAllFields.EF.Op.Bd.Hyp.Ok
