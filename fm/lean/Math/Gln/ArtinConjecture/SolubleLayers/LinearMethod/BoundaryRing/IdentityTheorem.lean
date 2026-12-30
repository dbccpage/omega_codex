import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.BoundaryValues
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Specialisation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.DominantTerm
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Annulus
open Filter Topology IsLocalRing
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.L.Edge
open Iwasawa Chars
variable {p : ℕ} [Fact p.Prime] {α G Λ C A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [NormedField C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C]
  [NormedCommRing A] [NormedAlgebra C A] [CompleteSpace A] [IsUltrametricDist A] {ι : Λ →+* A}
  (E : Edge p G) (hι : IsPoint ι) {x y : E.𝔸 Λ} [IsAdicComplete (maximalIdeal Λ) Λ] [CompleteSpace C] [IsAlgClosed C] (z : Roots p C)

def lc (x : E.𝔸 Λ) (n : ℤ) : Iwasawa Λ G := push Λ E.top.incl₀ ((E.top.coord Λ rfl).coeff n (map E.isHom_top (.id Λ) x))

theorem lc_eq_zero {n : ℤ} (h : E.lc x n = 0) : (E.top.coord Λ rfl).coeff n (map E.isHom_top (.id Λ) x) = 0 :=
  (map_eq_zero_iff _ (push_injective (p := p) (φ := E.top.incl₀) Subtype.val_injective)).1 h

theorem eq_zero_of_lc (h : ∀ n, E.lc x n = 0) : x = 0 :=
  (map_eq_zero_iff _ (map_id_injective Λ E.isHom_top)).1 ((E.top.coord Λ rfl).eq_zero fun n => E.lc_eq_zero (h n))

section
include hι

theorem ev_lc_congr {χ δ : Chars G C} (h : ∀ g, E.ℓ g = 1 → χ g = δ g) (n) : ev ι (E.lc x n) χ = ev ι (E.lc x n) δ := by
  rw [lc, hι.ev_push, hι.ev_push]; exact congrArg _ (DFunLike.ext _ _ fun d => h d.1 d.2.2)

theorem hasSum_lc (hx : x.IsOver) (δ : Chars G C) :
    ∀ᶠ χ in E.along δ, HasSum (fun n => E.top.t χ ^ n • ev ι (E.lc x n) δ) (E.val ι x χ) := by
  obtain ⟨c, m, h⟩ := isOver_map (.id Λ) E.isHom_top hx
  rw [← top_along, along, eventually_inf_principal]
  filter_upwards [E.top.eventually_conv hι (c + 1), E.val_map hι E.isHom_top (.id Λ) hx] with χ a (b : _ = E.val ι x χ) e
  simp only [← b, ← E.ev_lc_congr hι e]
  exact (E.top.coord Λ rfl).hasSum a h

variable (C) in
theorem exists_norm_lc_le (hx : x.IsOver) :
    ∃ M : ℝ, ∀ δ : Chars G C, ∀ᶠ χ in E.along δ, ∀ n, ‖ev ι (E.lc x n) δ‖ ≤ M * ‖E.val ι x χ‖ := by
  obtain ⟨M, hM⟩ := hι.bdd
  refine ⟨2 * M, fun δ => norm_coeff_le_sum (hι.evHom δ) (fun a => norm_ev_le hM a δ) (E.lc x) ?_ (E.hasSum_lc hι hx δ)⟩
  rw [← top_along]
  exact tendsto_nhdsWithin_iff.2 ⟨(E.top.tendsto_norm_t C).mono_left (E.top.along_le δ), .of_forall E.top.norm_t_lt⟩

theorem ev_lc_eq_zero (hx : x.IsOver) {δ : Chars G C} (h : ∃ᶠ χ in E.along δ, E.val ι x χ = 0) (n) : ev ι (E.lc x n) δ = 0 := by
  obtain ⟨M, H⟩ := E.exists_norm_lc_le C hι hx
  obtain ⟨χ, a, b⟩ := (h.and_eventually (H δ)).exists
  simpa [a] using b n

theorem eq_zero (hi : Function.Injective ι) (hx : x.IsOver) (δ : Chars G C)
    (h : ∀ ξ, IsOfFinOrder ξ → ∃ᶠ n in atTop, E.val ι x (E.θ z n * (δ * ξ)) = 0) : x = 0 :=
  E.eq_zero_of_lc fun n => hι.eq_zero hi δ fun ξ k => E.ev_lc_eq_zero hι hx ((E.tendsto_along z _).frequently (h ξ k)) n

theorem eq_of_val_eq (hi : Function.Injective ι) (hx : x.IsOver) (hy : y.IsOver) (δ : Chars G C)
    (h : ∀ ξ, IsOfFinOrder ξ → ∃ᶠ χ in E.along (δ * ξ), E.val ι x χ = E.val ι y χ) : x = y :=
  sub_eq_zero.1 <| E.eq_zero_of_lc fun n => hι.eq_zero hi δ fun ξ k => E.ev_lc_eq_zero hι (hx.sub hy)
    (((h ξ k).and_eventually (E.along_le _ (E.val_sub hι hx hy))).mono fun _ e => Eq.trans e.2 (sub_eq_zero.2 e.1)) n

theorem exists_lower (hi : Function.Injective ι) (hx : x.IsOver) (h0 : x ≠ 0) : ∃ a : Chars G C → A, Hol a ∧
    SeesOnly {g | E.ℓ g = 1} a ∧ (∃ δ, a δ ≠ 0) ∧ ∃ M : ℝ, ∀ δ, ∀ᶠ χ in E.along δ, ‖a δ‖ ≤ M * ‖E.val ι x χ‖ := by
  obtain ⟨n, hn⟩ := not_forall.1 (mt E.eq_zero_of_lc h0)
  exact ⟨ev ι (E.lc x n), hι.hol_ev _, seesOnly_iff.2 fun _ _ h => E.ev_lc_congr hι h n,
    not_forall.1 fun h => hn (hι.eq_zero (C := C) hi 1 fun _ _ => h _),
    (E.exists_norm_lc_le C hι hx).imp fun _ h δ => (h δ).mono fun _ h => h n⟩
end

theorem exists_measure_of_hol {ι : Λ →+* C} (hι : IsPoint ι) (hi : Function.Injective ι) (hx : x.IsOver)
    {f : Chars G C → C} (hf : Hol f) (h : ∀ᶠ χ in E.near C, E.val ι x χ = f χ) : ∃ a : Iwasawa Λ G, x = algebraMap _ _ a := by
  have key n (hn : n < 0) (δ : Chars G C) : ev ι (E.lc x n) δ = 0 := by
    refine (lcoeff_eq (E := E.top) rfl (a := fun n => ev ι (E.lc x n) δ) ?_ n).symm.trans
      (((hf.holNear E.top).extends_iff rfl).1 ⟨f, hf, .of_forall fun _ => rfl⟩ n hn δ)
    rw [top_along]
    filter_upwards [E.hasSum_lc hι hx δ, E.along_le δ h] with χ a (b : _ = _)
    simpa only [smul_eq_mul, mul_comm, b] using a
  exact ((E.top.coord Λ rfl).exists_eq_algebraMap fun n hn => E.lc_eq_zero (hι.eq_zero (C := C) hi 1 fun _ _ => key n hn _)).imp
    fun a ha => map_id_injective Λ E.isHom_top (by simp [ha])

variable (p A) in
structure Pointed where
  S : Type
  [ring : CommRing S] [loc : IsLocalRing S] [noeth : IsNoetherianRing S] [pc : PComplete p S]
  [compl : IsAdicComplete (maximalIdeal S) S]
  ι : S →+* A
  pt : IsPoint ι

namespace Pointed
attribute [instance] ring loc noeth pc compl

instance : Preorder (Pointed p A) where
  le P Q := ∃ f : P.S →+* Q.S, IsLocalHom f ∧ Q.ι.comp f = P.ι
  le_refl _ := ⟨.id _, inferInstance, rfl⟩
  le_trans _ _ _ := fun ⟨f, _, a⟩ ⟨g, _, b⟩ => ⟨g.comp f, inferInstance, by rw [← a, ← b]; rfl⟩

def Rep (P : Pointed p A) (f : Chars G C → A) (k : ℕ) : Prop :=
  ∃ x : E.𝔸 P.S, x.IsOver ∧ ∀ᶠ χ in E.near C, E.val P.ι x χ = (p : A) ^ k * f χ

variable {E} {P Q : Pointed p A} {f : Chars G C → A} {k : ℕ}

theorem Rep.mono (h : P.Rep E f k) (e : P ≤ Q) (j : ℕ) : Q.Rep E f (k + j) := by
  obtain ⟨x, hx, h⟩ := h
  obtain ⟨g, _, e⟩ := e
  have h1 := isOver_map g E.isHom_id hx
  have h2 := Bdry.isOver_algebraMap (I := E.I Q.S) (T := E.T Q.S) (algebraMap Q.S _ (p ^ j))
  refine ⟨_, h1.mul h2, ?_⟩
  filter_upwards [h, E.val_spec Q.pt g hx, E.val_mul Q.pt h1 h2, E.val_algebraMap Q.pt] with χ a b c d
  rw [c, b, e, a, d, ev_algebraMap, map_pow, map_natCast]; ring

theorem exists_char (P : Pointed p A) (χ : Chars G C) : ∃ Q ≥ P, ∃ η : G →* Q.Sˣ,
    (∀ g, (η g : Q.S) - 1 ∈ maximalIdeal Q.S) ∧ ∀ g, Q.ι (η g) = algebraMap C A (χ g) :=
  ⟨⟨Iwasawa P.S G, _, P.pt.isPoint_evHom χ⟩, ⟨algebraMap P.S (Iwasawa P.S G), inferInstance, RingHom.ext fun a => ev_algebraMap _ a χ⟩,
    (Iwasawa.of P.S).toHomUnits, fun g => (maximalIdeal_eq (p := p)).ge (of_sub_one_mem_adicIdeal _ g), fun g => ev_of _ g χ⟩

theorem exists_rep (hf : f ∈ E.valAlg C P.ι) : ∀ Q ≥ P, ∃ R ≥ Q, ∃ k, R.Rep E f k := by
  induction hf using Algebra.adjoin_induction with
  | mem f h =>
    obtain ⟨x, χ₀, hx, rfl⟩ := h
    intro Q hQ
    obtain ⟨R, hR, η, h1, h2⟩ := Q.exists_char χ₀
    obtain ⟨y, hy, h⟩ := Rep.mono (f := E.val (C := C) P.ι x) (k := 0) ⟨x, hx, by simp⟩ (hQ.le.trans hR) 0
    refine ⟨R, hR, 0, _, E.isOver_twist η h1 hy, ?_⟩
    filter_upwards [E.val_twist R.pt η h1 χ₀ h2 hy, (E.tendsto_mul χ₀).eventually h] with χ a b using a.trans b
  | algebraMap c =>
    intro Q _
    obtain ⟨k, hk⟩ := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one ((Pow.norm_p p C).trans_lt (Pow.inv_p_lt p))).mul_const
      c).norm.eventually_lt_const (u := 1) (by simp)).exists
    obtain ⟨R, hR, η, -, h⟩ := Q.exists_char (E.line (p ^ k * c))
    refine ⟨R, hR, k, _, Bdry.isOver_algebraMap (algebraMap R.S _ (η E.γ - 1)), (E.val_algebraMap R.pt).mono fun χ a => ?_⟩
    rw [a, ev_algebraMap]
    simpa [t, h] using congrArg (algebraMap C A) (E.t_line hk)
  | add f g _ _ hf hg =>
    intro Q hQ
    obtain ⟨R, hR, k, hf⟩ := hf Q hQ
    obtain ⟨S, hS, j, hg⟩ := hg R (hQ.le.trans hR)
    obtain ⟨x, hx, a⟩ := hf.mono hS j
    obtain ⟨y, hy, b⟩ := hg.mono le_rfl k
    refine ⟨S, hR.le.trans hS, k + j, _, hx.add hy, ?_⟩
    filter_upwards [a, b, E.val_add S.pt hx hy] with χ a b c
    rw [c, a, b, Pi.add_apply]; ring
  | mul f g _ _ hf hg =>
    intro Q hQ
    obtain ⟨R, hR, k, hf⟩ := hf Q hQ
    obtain ⟨S, hS, j, y, hy, b⟩ := hg R (hQ.le.trans hR)
    obtain ⟨x, hx, a⟩ := hf.mono hS 0
    refine ⟨S, hR.le.trans hS, k + j, _, hx.mul hy, ?_⟩
    filter_upwards [a, b, E.val_mul S.pt hx hy] with χ a b c
    rw [c, a, b, Pi.mul_apply]; ring

theorem exists_injective [Nontrivial A] (P : Pointed p A) : ∃ Q ≥ P, Function.Injective Q.ι := by
  obtain ⟨S, _, _, _, _, _, π, h, g, hπ, hg, e⟩ := exists_image p P.ι
  obtain ⟨M, r, h0, h1, H⟩ := P.pt
  refine ⟨⟨S, g, M, r, h0, h1, fun k a ha => ?_⟩, ⟨π, h, e.symm⟩, hg⟩
  rw [← map_maximalIdeal_of_surjective π hπ, ← Ideal.map_pow, Ideal.mem_map_iff_of_surjective π hπ] at ha
  obtain ⟨a, ha, rfl⟩ := ha
  simpa [e] using H k a ha

variable (p C A) in
include C in
theorem isUnit_p : IsUnit (p : A) := by
  simpa using (norm_pos_iff.1 ((Pow.inv_p_pos p).trans_eq (Pow.norm_p p C).symm)).isUnit.map (algebraMap C A)
end Pointed

include hι

theorem eventually_eq_zero {f : Chars G C → A} (hf : f ∈ E.valAlg C ι) (δ : Chars G C)
    (h : ∀ ξ, IsOfFinOrder ξ → ∃ᶠ n in atTop, f (E.θ z n * (δ * ξ)) = 0) : ∀ᶠ χ in E.near C, f χ = 0 := by
  nontriviality A
  obtain ⟨P, -, k, H⟩ := Pointed.exists_rep (P := ⟨Λ, ι, hι⟩) hf _ le_rfl
  obtain ⟨Q, hQ, hi⟩ := P.exists_injective
  obtain ⟨x, hx, H⟩ := H.mono hQ 0
  obtain rfl := E.eq_zero Q.pt z hi hx δ fun ξ k =>
    ((h ξ k).and_eventually ((E.tendsto_θ_mul z (δ * ξ)).eventually H)).mono fun n e => by rw [e.2, e.1, mul_zero]
  filter_upwards [H, E.val_zero Q.pt] with χ a b using ((Pointed.isUnit_p p C A).pow _).mul_right_eq_zero.1 (a.symm.trans b)

theorem zero_or_ne_zero {f : Chars G C → A} (hf : f ∈ E.valAlg C ι) (δ : Chars G C) :
    (∀ᶠ χ in E.near C, (∀ g, E.ℓ g = 1 → χ g = δ g) → f χ = 0) ∨
      ∀ᶠ χ in E.near C, (∀ g, E.ℓ g = 1 → χ g = δ g) → f χ ≠ 0 := by
  obtain ⟨P, -, k, x, hx, H⟩ := Pointed.exists_rep (P := ⟨Λ, ι, hι⟩) hf _ le_rfl
  have H := H.filter_mono (E.along_le δ)
  suffices (∃ᶠ χ in E.along δ, f χ = 0) → ∀ᶠ χ in E.along δ, f χ = 0 from
    (or_iff_not_imp_right.2 this).imp eventually_inf_principal.1 eventually_inf_principal.1
  intro h
  have := E.ev_lc_eq_zero P.pt hx ((h.and_eventually H).mono fun _ e => by rw [e.2, e.1, mul_zero])
  filter_upwards [H, E.hasSum_lc P.pt hx δ] with χ a b
  exact ((Pointed.isUnit_p p C A).pow _).mul_right_eq_zero.1 (a.symm.trans (by simpa [this] using b.tsum_eq.symm))

end ArtinSoluble.L.Edge
