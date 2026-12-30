import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.Faces
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.Summands
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.FlagIndependence
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TripodSolutions.IntegralHeckeFunctions
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Function
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n k : ℕ} {S : D.K.Lev}
  {J : Type} [Fintype J] {d : Exp J n} {Q Z : Set (Fin n ⊕ J)} {e : Fin (k + 1) → Fin (n + 1)} {π : Equiv.Perm (Fin (n + 1))} {E : Scal O}
variable {𝔜 : Chain O A} [IsIntegrallyClosed E.Λ] {R R' : ArtinLocalAlgebra E.κ}

section
variable {a : J} {z : PlainUniversalRing O D J n →ₐ[O] E.Λ} {x x' : Tay E (PlainUniversalRing O D J n) R}
theorem at_map (h : At S d z x) (f : R →ₐ[E.κ] R') : At S d z (x.map f) :=
  ⟨h.pt, fun _ m => (congrArg f (h.mem m)).trans (map_zero f), fun v g i => (congrArg f (h.δ v g i)).trans (f.commutes (algebraMap E.Λ E.κ _))⟩
theorem at_comp (h : At S d z x) (φ : PlainUniversalRingEmpty O D k →ₐ[O] _) : (x.comp φ).pt = z.comp φ := by rw [Tay.comp_pt, h.pt]
theorem at_le (h : At S d z x) : fl O S d ∅ 1 ≤ RingHom.ker z := h.pt ▸ h.mem.trans (ker_le x)
theorem at_const (h : At S d z x) (F : IsFigure d Q Z e) : (x.comp (figureAlgHom O D d Q e)).sol.toPar = (x.comp (figureAlgHom O D d Q e)).const.toPar := by
  rw [Tay.sol, Tay.const, Tay.comp_f, Tay.comp_pt, F.map_eq, F.map_eq, h.pt]
  exact Par.ext (((fl_le_ker_iff x.f).1 h.mem).2.2.w.trans ((congrArg (algebraMap E.Λ R) ((fl_le_ker_iff z).1 (at_le h)).2.2.w).trans (map_zero _)).symm)
    (funext₃ fun v g i => h.δ v g (e i))
theorem fl_singleton_le_ker (l : fl O S d ∅ π ≤ x.ker) {q} (z : parameters₂ x.sol q = 0) : fl O S d {q} π ≤ x.ker :=
  fl_le_iff_fl_empty_le.2 ⟨l, by rintro _ rfl; rwa [Tay.sol, FigureSolutions.parameters_map] at z⟩

theorem above_data {x : Tay E (PlainUniversalRingEmpty O D k) R} {h : Tay E (NormalisedHeckeRing 𝔜 S k) R} (a : Above h.f x.f) : h.pt.comp (Algebra.algHom O (𝕋 O D.K k) _) = x.pt.comp (plainDataHom O D k) :=
  AlgHom.ext fun s => FaithfulSMul.algebraMap_injective _ E.κ <| (h.res _).symm.trans ((congrArg R.r (above_alg a s)).trans (x.res _))

theorem exists_val {α β : Type} [Nonempty β] {P : Prop} {r : α → Prop} (f : α → β) (u : P → ∃! h, r h) : ∃ g, P → ∀ h, r h → g = f h :=
  if c : P then let ⟨h, _, u⟩ := u c; ⟨f h, fun _ k r => by rw [u k r]⟩ else ⟨Classical.arbitrary _, (absurd · c)⟩

variable (d Q π z x) in
abbrev Vals (h : Tay E (NormalisedHeckeRing 𝔜 S n) R) : Prop := Over (sat (fl O S d ∅ π) (RingHom.ker z)) (figureAlgHom O D d Q π) h.f x.f

variable (N : Near S d 𝔜 a (RingHom.ker z))
include N
theorem Near.isFn (F : Fits d Q ∅ π π a) (l : fl O S d ∅ π ≤ RingHom.ker z) {θ : NormalisedHeckeRing 𝔜 S n} {P : Polynomial (𝕋 O D.K n)} (r : P.Monic ∧ P.eval₂ (algebraMap _ _) θ = 0)
    {s t : 𝕋 O D.K n} (f : t • θ = algebraMap _ _ s) : ∃ a b, IsFn S d π (RingHom.ker z) P s t a b ∧ Frac (sat (fl O S d ∅ π) (RingHom.ker z)) (figureAlgHom O D d Q π) θ a b := by
  obtain ⟨a, b, ne, q, e, k⟩ := (N.sheet F (N.gen l).2).quot F.ok (N.gen l).1 θ
  rw [F.comp_data] at e k
  exact ⟨a, b, ⟨r.1, ne, e s t f, k P r.2⟩, q⟩

variable (F : Fits d Q ∅ (1 : Equiv.Perm (Fin (n + 1))) 1 a) (hx : At S d z x)
include F hx
theorem Near.vals : ∃! h : Tay E (NormalisedHeckeRing 𝔜 S n) R, Vals d Q 1 z x h := by
  obtain ⟨c, P⟩ := N.gen (at_le hx)
  obtain rfl := hx.pt
  exact (N.sheet F P).exists_over F.ok c hx.mem

variable (loc : IsLocalHom z) (sm : SmoothAt (plainLocalToUniversal O D J n) (plainLocalIdeal O D d D.K.G) (plainSolutionIdeal O d D.K.G S) (RingHom.ker z)) {h h' : Tay E (NormalisedHeckeRing 𝔜 S n) R} (v : Vals d Q 1 z x h)
include loc sm v
theorem Near.turn (pt : x'.pt = z) (v' : Vals d Q 1 z x' h') (u : Turns d x x') : h = h' := tay_ext <| AlgHom.ext fun θ => by
  obtain ⟨s, t, -, f⟩ := (N.sheet F (N.gen (at_le hx)).2).frac θ
  obtain ⟨P, r⟩ := integralClosure.isIntegral θ
  obtain ⟨a, b, fn, q⟩ := N.isFn F (at_le hx) r f
  obtain rfl := hx.pt
  have := Turns.eq F.ok loc sm (plainSolutionIdeal_le_fl.trans hx.mem) fn u
  rw [← v θ a b q, ← v' θ a b q] at this
  exact (((jet_unit x).2 fn.ne).mul ((jet_unit x' (b := b)).2 (by rw [Tay.prime, pt]; exact fn.ne))).mul_left_cancel (by linear_combination this)

theorem Near.swap {Q'} (F' : Fits d Q' ∅ π π a) (l : fl O S d ∅ π ≤ RingHom.ker z) (v' : Vals d Q' π z x h') (u : Swaps d π x) : h = h' := tay_ext <| AlgHom.ext fun θ => by
  obtain ⟨s, t, nt, f⟩ := (N.sheet F (N.gen (at_le hx)).2).frac θ
  obtain ⟨P, r⟩ := integralClosure.isIntegral θ
  obtain ⟨a, b, fn, q⟩ := N.isFn F (at_le hx) r f
  obtain ⟨a', b', fn', q'⟩ := N.isFn F' l r f
  obtain rfl := hx.pt
  have := Swaps.eq F.ok loc sm (plainSolutionIdeal_le_fl.trans hx.mem) fn u fn' (N.dom F nt)
  rw [← v θ a b q, ← v' θ a' b' q'] at this
  exact (((jet_unit x).2 fn.ne).mul ((jet_unit x).2 fn'.ne)).mul_left_cancel (by linear_combination this)

omit N F loc sm v in
theorem swaps_le (u : Swaps d π x) : fl O S d ∅ π ≤ x.ker := by
  obtain ⟨ι, -, F, -, -, h, -⟩ := u
  refine (fl_le_ker_iff _).2 ⟨plainSolutionIdeal_le_fl.trans hx.mem, nofun, show Flagged π x.sol.toLoc from ?_⟩
  rw [← F.map]
  exact ⟨(congrArg F.f h.w).trans (map_zero _), fun v g i k o => (congrArg F.f (h.tri v g i k o)).trans (map_zero _), fun v g i => congrArg F.f (h.chr v g i)⟩
end

variable {μ : WildPrime D.K → ℤ} {z : U₃ O D →ₐ[O] E.Λ} {Q Z : Set (Fin (n₃ D) ⊕ Fin 3)} {e : Fin (k + 1) → Fin (n₃ D + 1)} {x : Tay E (U₃ O D) R}

variable (Z e) in
structure Piece : Prop where
  le : Z ⊆ .range (sIx D)
  figureAux : Z ⊆ Q₂ D → IsFigure (d₃ D) (Q₂ D) Z e
  mono : StrictMono e
theorem Piece.fits (h : Piece Z e) : Fits (d₃ D) (Q₂ D) Z e 1 0 := ⟨h.figureAux (h.le.trans s_le), h.mono, fun h => h.1 rfl, h.le.trans s_le⟩
theorem one_le (a) : {sIx D a} ⊆ Set.range (sIx D) := Set.singleton_subset_iff.2 ⟨a, rfl⟩
theorem pVx (a) : Piece {sIx D a} (vx D a) := ⟨one_le _, isFigure_vx rfl, vx_strictMono⟩
theorem pAb : Piece {sIx D 2} (ab D) := ⟨one_le _, isFigure_ab rfl, ab_mono⟩
theorem pAc : Piece {sIx D 1} (ac D) := ⟨one_le _, isFigure_ac rfl, ac_mono⟩
theorem pBc : Piece {sIx D 0} (bc D) := ⟨one_le _, isFigure_bc rfl, bc_strictMono⟩
theorem Piece.all (h : Piece Z e) : Piece (.range (sIx D)) e := ⟨le_rfl, h.fits.toIsFigure.mono h.le, h.mono⟩
theorem fits_range_inl : Fits (d₃ D) (.range .inl) ∅ (1 : Equiv.Perm (Fin (n₃ D + 1))) 1 0 := ⟨isFigure_abc, strictMono_id, by simp, Set.empty_subset _⟩
theorem fits_bac : Fits (d₃ D) {.inr 1, .inr 2} ∅ (swapFirstTwoBlocks D) (swapFirstTwoBlocks D) 0 := ⟨isFigure_swapFirstTwoBlocks, by rw [Equiv.symm_comp_self]; exact strictMono_id, by simp, Set.empty_subset _⟩
theorem cutsAc : Cuts (d₃ D) (.range (sIx D)) (ac D) {2 * D.b} := fun j h => ⟨_, ⟨0, rfl⟩, pos_A ac_le j h⟩

variable (S 𝔜 μ z) in
structure Centre : Prop where
  near : Near S (d₃ D) 𝔜 0 (RingHom.ker z)
  shape : Shape μ z
  mem : plainSolutionIdeal O (d₃ D) D.K.G S ≤ RingHom.ker z

variable (z e) in
abbrev Has (ρ : OrdRatio E 𝔜 S) : Prop := IsRoot ρ.q ((z.comp (leg O D e)).comp (plainDataHom O D k)) ρ.α

namespace Centre
variable (H : Centre S 𝔜 μ z) (ρ : OrdRatio E 𝔜 S)
include H
theorem pt : Pt S (d₃ D) (.range (sIx D)) 1 (RingHom.ker z) (RingHom.ker z) :=
  ⟨RingHom.ker_isPrime z, (fl_le_ker_iff z).2 ⟨H.mem, fun q => (H.shape.parameterEqZeroIff q).2, H.shape.flag⟩, le_rfl, fun q => (H.shape.parameterEqZeroIff q).1⟩
theorem sheet (P : Piece Z e) : IsRegularSheetPoint S 𝔜 (RingHom.ker (z.comp (leg O D e))) := H.near.sheet P.all.fits H.pt

theorem face {π} (F : Fits (d₃ D) Q Z e π 0) (one : Q = Q₂ D ∨ Z.Subsingleton) (pt : x.pt = z) (l : fl O S (d₃ D) Z π ≤ x.ker) {k₁ k₂} {e₁ : Fin (k₁ + 1) → _} {e₂ : Fin (k₂ + 1) → _}
    (P₁ : Piece Z e₁) (P₂ : Piece Z e₂) (no : ¬ Has z e₂ ρ) (s : Bool)
    (sum : k₁ + k₂ + 1 = k ∧ k ≤ 6 * D.b + 2 ∧ (k₁ = 2 * D.b ∨ k₁ = 4 * D.b + 1) ∧ (k₂ = 2 * D.b ∨ k₂ = 4 * D.b + 1)) (cut : Cuts (d₃ D) Z e {bif s then k₁ else k₂})
    (s₁ : e ∘ sh (bif s then 0 else k₂ + 1) = e₁) (s₂ : e ∘ sh (bif s then k₁ + 1 else 0) = e₂) :
    ∃ (h : Tay E (NormalisedHeckeRing 𝔜 S k) R) (h₁ : Tay E (NormalisedHeckeRing 𝔜 S k₁) R) (h₂ : NormalisedHeckeRing 𝔜 S k₂ →ₐ[O] E.Λ), Over (sat (fl O S (d₃ D) ∅ π) (RingHom.ker z)) (figureAlgHom O D (d₃ D) Q e) h.f x.f ∧
      Above h₁.f (x.comp (leg O D e₁)).f ∧ (ρ.Reg h.pt → Has z e₁ ρ → ρ.G h = ρ.G h₁) ∧ (ρ.Reg h.pt ↔ ρ.Reg h₁.pt ∧ ρ.Reg h₂) ∧
      Above h₁.pt (z.comp (leg O D e₁)) ∧ Above h₂ (z.comp (leg O D e₂)) ∧
      (IsRegularSheetPoint S 𝔜 (RingHom.ker (z.comp (figureAlgHom O D (d₃ D) Q e))) → Above h.f (x.comp (figureAlgHom O D (d₃ D) Q e)).f) := by
  subst pt
  have dv {k} (h : k = 2 * D.b ∨ k = 4 * D.b + 1) : 2 * D.b + 1 ∣ k + 1 := h.elim (fun h => ⟨1, by omega⟩) fun h => ⟨2, by omega⟩
  obtain ⟨h, h₁, h₂, f, v, a, a₁, a₂⟩ := H.near.face H.shape.loc F l ⟨k₁, k₂, s, sum.1⟩ cut one P₁.fits P₂.fits s₁ s₂ (H.sheet P₁) (H.sheet P₂)
  obtain ⟨r, g⟩ := ρ.face _ h h₁ h₂ (by rw [N_eq]; omega) (dv sum.2.2.1) (dv sum.2.2.2) f (by rw [above_data a₂]; exact no)
  rw [above_data a₁] at g
  exact ⟨h, h₁, h₂.pt, v, a₁, g, r, IsRegularSheetPoint.pt (x := x.comp _) (H.sheet P₁) a₁, IsRegularSheetPoint.pt (x := x.comp _) (H.sheet P₂) a₂, a⟩

theorem has_pair (r : Has z (vx D 0) ρ) : Has z (ab D) ρ ∧ Has z (ac D) ρ := by
  rw [Has, root_iff (fVx _)] at r
  rw [Has, Has, root_iff fAb, root_iff fAc, charpoly_figureMatrix_eq_mul (e := ac D) (e₁ := vx D 0) (e₂ := vx D 2) rfl (s_zero H.shape 0) ac_le legs% legs%,
    charpoly_figureMatrix_eq_mul (e := ab D) (e₁ := vx D 0) (e₂ := vx D 1) rfl (s_zero H.shape 0) (fun _ => .rfl) legs% legs%]
  exact ⟨r.dvd (dvd_mul_right ..), r.dvd (dvd_mul_right ..)⟩

omit H in
theorem cuts_third_summand : Cuts (d₃ D) {sIx D 2} (1 : Equiv.Perm (Fin (n₃ D + 1))) {2 * D.b + 2 * D.b + 1} := fun j (h : j.1 = _) =>
  ⟨.inl j, congrArg Sum.inl (Fin.ext (by dsimp only; omega)), by simp [ex_inl]⟩

variable (rC : ¬ Has z (vx D 2) ρ) (reg : ∀ h, Above (𝔜 := 𝔜) (S := S) h (z.comp (leg O D (ab D))) → ρ.Reg h) (zAC : ρ.Zero (z.comp (leg O D (ac D))))
include rC reg zAC
theorem regular (hx : At S (d₃ D) z x) {h : Tay E (NormalisedHeckeRing 𝔜 S _) R} (v : Vals (d₃ D) (.range .inl) 1 z x h) : ρ.Reg h.pt := by
  obtain ⟨R', f, res⟩ : ∃ (R' : ArtinLocalAlgebra E.κ) (f : R →ₐ[E.κ] R'), RingHom.ker z ≤ (x.map f).ker :=
    ⟨⟨E.κ, .id _ _⟩, R.r, fun a m => show R.r (x.f a) = 0 by rw [x.res, hx.pt, RingHom.mem_ker.1 m, map_zero]⟩
  have l := H.pt.mem.trans res
  have hx := at_map hx f
  obtain ⟨k, _, c, -, -, -, r, -, ac, a⟩ := H.face ρ pAc.all.fits (.inl rfl) hx.pt l (pVx 0).all (pVx 2).all rC true (by omega) cutsAc legs% legs%
  have rc := (r.1 (zAC _ k (at_comp hx _) (a (H.sheet pAc)) (at_const hx fAc)).1).2
  obtain ⟨k, _, c', v', -, -, r, ab, ac', -⟩ := H.face ρ (Z := {sIx D 2}) (fits_range_inl.mono (by simp [sIx])) (.inr Set.subsingleton_singleton) hx.pt
    (fl_le_iff_fl_empty_le.2 ⟨hx.mem, fun q m => l (prm_mem_fl_of_mem (one_le _ m))⟩) pAb (pVx 2) rC true (by unfold n₃; omega) cuts_third_summand legs% legs%
  obtain rfl : k = h.map f := (H.near.vals fits_range_inl hx).unique v' (Over.map v (Scal.res f))
  obtain rfl := (H.sheet (pVx 2)).unique ac ac'
  exact r.2 ⟨reg _ ab, rc⟩

theorem isRatio (sm : SmoothAt (plainLocalToUniversal O D _ _) (plainLocalIdeal O D (d₃ D) D.K.G) (plainSolutionIdeal O (d₃ D) D.K.G S) (RingHom.ker z)) (rA : Has z (vx D 0) ρ) (rB : ¬ Has z (vx D 1) ρ)
    (zA : ρ.Zero (z.comp (leg O D (vx D 0)))) : ∃ G G₂, IsRatio S z G G₂ ∧
      ∀ R x, At S 0 (z.comp (leg O D (ab D))) x → ∃ h : Tay E (NormalisedHeckeRing 𝔜 S _) R, Above h.f x.f ∧ G₂ R x = ρ.G h := by
  have o {R} {x : Tay E _ R} (h : At S 0 (z.comp (leg O D (ab D))) x) : IsRegularSheetPoint S 𝔜 x.prime := by rw [Tay.prime, h.pt]; exact H.sheet pAb
  have V {R} {x : Tay E _ R} := H.near.vals (x := x) fits_range_inl
  have Rg {R} {x : Tay E _ R} (hx) {h} := H.regular ρ rC reg zAC (x := x) hx (h := h)
  choose G hG using fun (R : ArtinLocalAlgebra E.κ) (x : Tay E _ R) => exists_val ρ.G (V (x := x))
  choose G₂ hG₂ using fun (R : ArtinLocalAlgebra E.κ) (x : Tay E _ R) => exists_val ρ.G fun h : At S 0 (z.comp (leg O D (ab D))) x =>
    existsUnique_of_exists_of_unique ((o h).exists_jet h.mem) fun _ _ a b => tay_ext ((o h).unique a b)
  refine ⟨G, G₂, ⟨fun f x hx => ?_, fun f x hx => ?_, fun x hx s => ?_, fun x hx s u => ?_, fun x hx s => ?_, fun x x' hx hx' u => ?_⟩,
    fun R x hx => ((o hx).exists_jet hx.mem).imp fun h a => ⟨a, hG₂ _ _ hx h a⟩⟩
  · obtain ⟨h, v, -⟩ := V hx
    rw [hG _ _ hx h v, hG _ _ (at_map hx f) (h.map f) (Over.map v (Scal.res f)), ρ.nat]
  · obtain ⟨h, v⟩ := (o hx).exists_jet hx.mem
    rw [hG₂ _ _ hx h v, hG₂ _ _ (at_map hx f) (h.map f) ((o hx).comp v (Scal.res f) fun _ n => ((jet_unit (x.map f)).2 n).isRegular), ρ.nat]
  · obtain ⟨h, h₁, -, v, a, g, -⟩ := H.face ρ (Z := {sIx D 0}) (fits_range_inl.mono (by simp [sIx])) (.inr Set.subsingleton_singleton) hx.pt (fl_singleton_le_ker hx.mem s) (pVx 0) pBc
      (fun r => (isRoot_leg_one_or_leg_two H.shape r).elim rB rC) true (by unfold n₃; omega) (fun j h => ⟨_, rfl, pos_A (fun _ => .rfl) j h⟩) legs% legs%
    rw [hG _ _ hx h v, g (Rg hx v) rA]
    exact (zA _ h₁ (at_comp hx _) a (at_const hx (fVx 0))).2
  · have l := swaps_le hx u
    obtain ⟨h, h₁, -, v', a, g, -⟩ := H.face ρ (Z := {sIx D 1}) (fits_bac.mono (by simp [sIx])) (.inr Set.subsingleton_singleton) hx.pt (fl_singleton_le_ker l s) pAc (pVx 1)
      rB false (by unfold n₃; omega) (fun j (h : j.1 = 2 * D.b) => ⟨.inr 1, rfl, by simp [ex_l1', h]⟩) legs% legs%
    obtain ⟨k, v, -⟩ := V hx
    obtain rfl := H.near.swap fits_range_inl hx H.shape.loc sm v fits_bac (hx.pt ▸ l.trans (ker_le x)) v' u
    rw [hG _ _ hx _ v, g (Rg hx v) (H.has_pair ρ rA).2]
    exact (zAC _ h₁ (at_comp hx _) a (at_const hx fAc)).2
  · have l := fl_singleton_le_ker hx.mem s
    obtain ⟨h, h₁, -, v, a, g, -⟩ := H.face ρ (Z := {sIx D 2}) (fits_range_inl.mono (by simp [sIx])) (.inr Set.subsingleton_singleton) hx.pt l pAb (pVx 2)
      rC true (by unfold n₃; omega) cuts_third_summand legs% legs%
    rw [hG _ _ hx h v, g (Rg hx v) (H.has_pair ρ rA).1]
    exact (hG₂ _ _ ⟨at_comp hx _, fun _ m => l (pAb.fits.fl_le_comap_figureAlgHom pAb.fits.ord m),
      fun v g i => by rw [← hx.pt]; exact congrArg (·.δ v g i) (at_const hx fAb)⟩ h₁ a).symm
  · obtain ⟨h, v, -⟩ := V hx
    obtain ⟨h', v', -⟩ := V hx'
    rw [hG _ _ hx h v, hG _ _ hx' h' v', H.near.turn fits_range_inl hx H.shape.loc sm v hx'.pt v' u]
end Centre

end ArtinAllFields.EF.LocalAtP.TripodSolutions.IntegralHeckeFunctions
