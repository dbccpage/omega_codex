import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.CechComplexes.ThreeSystems
namespace ArtinSoluble.R.Glue
open Function ArtinSoluble.Cech Cx
variable {R S P G : Type} [CommRing R] [CommRing S] [Algebra R S] [Group G] {u : R} {f : Fin 5 → R} {F : Frame G}
  {Pr : Probing F.ι} {p : ℕ} {D : Family P G Pr.Stage u f}

variable (D S) in
structure Family.ModelsXY : Prop where
  X : ∀ a : Pr.Stage, F.Bot a.L a.L → HasModel (algebraMap R S u) False ((D.datum none a).cx (.bar u f S))
  Y : ∀ t (a : Pr.Stage), F.Bot a.L a.L → HasModel (algebraMap R S u) False (cech ((D.inc (.bar u f S) t).coker.obj a))

theorem Family.coker_zero (A : Coeff u f S) (t a) (x : (cech ((D.inc A t).coker.obj a)).X 0) : x = 0 := by
  have key I n (hn : n ≤ 0) : ∀ x y : (((D.inc A t).coker.obj a).obj I).X n, x = y := by
    obtain rfl := Nat.le_zero.1 hn; rintro ⟨x⟩ ⟨y⟩; rfl
  exact cech_ext fun k => key _ _ k.deg_le _ _

namespace Family.Hyp
variable (h : D.Hyp p) (hS : RingHyp p (algebraMap R S u))
include h hS

theorem quasiIso_coker_res (t) {a b : Pr.Stage} (k : a ≤ b) (e : a.L = b.L) : ((D.inc (.hat u f S) t).coker.two.res k).IsQuasiIso := by
  refine quasiIso_truncMap (φ := ((D.inc (.hat u f S) t).coker.map k 1).cech) (coker_zero _ _ _) (coker_zero _ _ _) (Map.bijective_cech fun I n => ?_)
  have L := (Coeff.hat u f S).lives I
  have q (w n) : Bijective ((((D.sys (.hat u f S) w).map k 1).app I).H n) := bijAt_bot.1 (quasiIso_pieceMap L (D.datum_mono w k) le_rfl rfl
    (by simp [h.N_eq, e]) (onto_piece L (D.datum_mono w k) le_rfl (hS.nice_hat I)) n)
  have s := h.shortExact_inc_toCoker (.hat u f S) t a I
  have s' := h.shortExact_inc_toCoker (.hat u f S) t b I
  have i (n x) := ((D.inc (.hat u f S) t).nat k 1 I n x).symm
  have j (n x) := ((D.inc (.hat u f S) t).toCoker.nat k 1 I n x).symm
  have sq {A B A' B' : Cx S} {i : A.Hom B} {i' : A'.Hom B'} {α : A.Hom A'} {β : B.Hom B'} (e : ∀ n x, i'.f n (α.f n x) = β.f n (i.f n x)) (n) :
      i'.H n ∘ₗ α.H n = β.H n ∘ₗ i.H n := by rw [← H_comp, ← H_comp, show i'.comp α = β.comp i from Cx.Hom.ext e]
  exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective _ _ _ _ _ _ _ _ _ _ _ _ _ (sq i n) (sq j n)
    (LinearMap.ext (by exact s.δ_natural s' _ _ _ i j)) (sq i (n + 1)) (s.exact₁ n) (s.exact₂ n) (s.exact₃ n)
    (s'.exact₁ n) (s'.exact₂ n) (s'.exact₃ n) (q _ _).2 (q _ _) (q _ _) (q _ _).1

variable [Fact p.Prime] (hM : D.ModelsXY S)
include hM

theorem liftedX : Lifted p (algebraMap R S u) False (D.change (Coeff.red u f S) none) :=
  h.lifted_of hS (h.isOver hS _) (red_change _) hM.X

theorem liftedQuot (t) : Lifted p (algebraMap R S u) False (D.changeY (Coeff.red u f S) t) :=
  h.lifted_of hS (fun {_ a} k e hb => (h.isOver hS _ k e hb).quotient (h.isOver hS _ k e hb) (h.shortExact_inc_toCoker _ t)
      fun I => split_piece ((Coeff.hat u f S).lives I) (D.datum_le t a) rfl rfl (h.split _ a hb I))
    (fun a I n => red_coker (φ := ((D.inc _ t).app a).app I) (φ' := ((D.inc _ t).app a).app I) (by simp)
      (red_change (some t) a I n).surj (red_change none a I n)) (hM.Y t)

theorem raw_triangle_X : (D.tri (.hat u f S)).X.Raw p := (h.liftedX hS hM).raw (h.qis hS _)

theorem raw_triangle_Y (t) : ((D.tri (.hat u f S)).Y t).Raw p := (h.liftedQuot hS hM t).raw (h.quasiIso_coker_res hS t)

end Family.Hyp
end Glue

open T2
variable {A G : Type} [CommRing A] [Group G]

structure Tri.TruthXY [TopologicalSpace G] (F : Frame G) (𝔫 : Ideal A) (N : Tri A G F.ι) where
  X0 : Realises F (N.X.sys (tor A false (A ⧸ 𝔫))) (fun _ x => x = 0) (A ⧸ 𝔫) (fun _ (ω : Unit) => ω)
    (fun _ _ => True) (fun _ _ => True)
  X1 : Realises F (N.X.sys (tor A true (A ⧸ 𝔫))) (fun _ x => x = 0) (A ⧸ 𝔫) (fun g x => g * x * g⁻¹)
    (fun B x => x ∈ F.grp B ⊓ F.M) F.IsH1
  Y0 : ∀ t, Realises F ((N.Y t).sys (tor A false (A ⧸ 𝔫))) (fun _ x => x = 0) (A ⧸ 𝔫) (fun g v => g • v)
    (fun _ v => v ∈ F.strict t) (F.IsLoc0 t)
  Y1 : ∀ t, Realises F ((N.Y t).sys (tor A true (A ⧸ 𝔫))) (fun _ x => x = 0) (A ⧸ 𝔫)
    (fun g ω => (g • ω.1, g * ω.2 * g⁻¹)) (F.LocDom t) (F.IsLoc1 t)
  loc0 : ∀ t {B}, F.Bot B B → ∀ x, ∀ v ∈ F.strict t,
    (Y0 t).j B ((tor A false (A ⧸ 𝔫)).map ((N.loc t).app B) x) v = X0.j B x ()
  loc1 : ∀ t {B}, F.Bot B B → ∀ x ω, F.LocDom t B ω →
    (Y1 t).j B ((tor A true (A ⧸ 𝔫)).map ((N.loc t).app B) x) ω = X1.j B x ω.2
  spanX : ∀ {B}, F.Bot B B → (N.X.obj B).free.Spans 𝔫
  spanY : ∀ t {B}, F.Bot B B → ((N.Y t).obj B).free.Spans 𝔫

end ArtinSoluble.R
