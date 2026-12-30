import Gln.GaussianModel.ArthurParameters.Trace.Limit.ArcConvergence
import Gln.GaussianModel.ArthurParameters.Degeneration.ReesDegeneration.Points

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
noncomputable section
namespace ArthurParameters.Limit
open Cartan Chevalley Word Function IsLocalRing RamanujanBound Variety Cut.Jet
open Cut (Chart Sec sec toSec van)
open scoped MatrixGroups LaurentSeries
variable {ι n k K R : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [CommRing R]
  [Algebra k R] {C : Cartan ι} {G : Chevalley C n} {w w' : List C.Node} {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K] {Z : Variety k}
  [Z.Projective] [Z.Integral] [IsDomain Z.A] [Fact (ringChar k).Prime]

structure IsSite {T : Cut.Cone k} (ψ : Chart Z T) (S : Set Z.Point) : Prop extends HasEnoughLeadingTerms ψ where
  smooth : ∀ x ∈ ψ.core, Algebra.IsSmoothAt k x.ideal
  jets (j : ℕ) : ∃ g, ∀ n : ℕ, n < j → ∀ u ∈ T.sec (0, n), ∃ f ∈ sec Z g, tr T.core j (ψ.pull f) = tr T.core j (T.germ u) ∧ f ∈ ψ.fil n ∧ ψ.coeff n f = u
  apart : ∀ x ∈ S, x ∉ ψ.core → ∃ g, ∃ f ∈ sec Z g, f ∈ ψ.fil 1 ∧ f ∉ van x ∧ ∃ f ∈ sec Z g, f ∈ ψ.fil 0 ∧ ψ.coeff 0 f = 1

theorem isSite {Γ : Type} [Group Γ] {D : Z.Covering Γ} [D.Smooth] {T} (𝒦 : Cut.Carrier D T) {i} (c : 𝒦.Site i) : IsSite (𝒦.chart c) D.Z where
  lead := ⟨_, 𝒦.eventually_lead c⟩
  unit := 𝒦.exists_unit c
  smooth x m := ‹D.Smooth›.1 x (𝒦.core_subset c m)
  jets j := (𝒦.eventually_jet c 0 j).exists.elim fun l h => ⟨0 + l • 𝒦.L i, fun n lt u m => by
    obtain ⟨f, p, e⟩ := h _ (by simpa using Cut.Cone.germ_mem m)
    exact ⟨f, p, e, Chart.lead_of_jet p (by simpa [𝒦.near]) e (by simpa [𝒦.near] using mod_cast lt.trans_le (Nat.le_mul_of_pos_left _ (T i).unit_pos))⟩⟩
  apart x m no := by
    classical
    suffices ∃ᶠ j : ℕ in .atTop, ∃ f ∈ sec Z (0 + j • 𝒦.L i), tr (T i).core 1 ((𝒦.chart c).pull f) = 0 ∧ f ∉ van x by
      obtain ⟨j, ⟨f, p, z, no⟩, h⟩ := (this.and_eventually (𝒦.eventually_lead c 0 0)).exists
      exact ⟨_, f, p, Chart.fil_mono (Chart.fil_of_jet p z) (by simpa [𝒦.near] using! (T i).unit_pos), no, h 1 (by rw [map_zero]; exact SetLike.one_mem_graded _)⟩
    have B := 𝒦.base i
    by_cases z : x ∈ Z.zeros B.J
    · obtain ⟨d, y, core, rfl⟩ := B.near x z x m le_rfl
      refine (𝒦.eventually_jets i 0 1).frequently.mono fun j h => ?_
      obtain ⟨f, p, e⟩ := h (fun d => if d = c then 0 else 1) fun d => by rw [map_zero]; split_ifs; exacts [zero_mem _, SetLike.one_mem_graded _]
      refine ⟨f, p, by simp [e], ?_⟩
      simp [(𝒦.chart d).mem_van core p, Cut.Cone.value_congr core (e d), show d ≠ c from fun e => no ⟨y, core, e ▸ rfl⟩]
    obtain ⟨f, p, no⟩ := Set.not_subset.1 (mt (fun l => B.span.trans_le (Ideal.span_le.2 l)) z)
    have : tr (T i).core 1 ((𝒦.chart c).hom f) = tr _ _ 0 := tr_mono ((B.jet c (B.span.ge (Ideal.subset_span p))).trans (map_zero _).symm) B.n_pos
    exact Filter.frequently_atTop.2 fun j => ⟨(j + 1) * B.b, by nlinarith [B.pos], toSec Z (f ^ (j + 1)),
      Cut.Sat.of_mem (by simpa only [zero_add, mul_smul] using SetLike.pow_mem_graded (j + 1) (B.mem f p)), by simp [this],
      fun m => no (x.isPrime.mem_of_pow_mem _ ((Cut.Sat.of_mem_ideal (Ideal.one_notMem _)).1 m))⟩

namespace IsSite
variable {T : Cut.Cone k} {ψ : Chart Z T} {S : Set Z.Point} (h : IsSite ψ S) {τ : V} (ne : τ.1 ≠ 0) {v : Sec Z →ₐ[k] K} {y : T.Pt} (o : Centred ψ τ.1 v V y)
  {e : Z.A →ₐ[k] V} (he : Z.irr.map e = ⊤) {χ : AddChar Z.G K} (hv : ∀ s : Z.Form, e s.val = χ s.deg * v (toSec Z s.val))
include ne o he hv

theorem exists_dvd : ∃ E : Sec Z →ₐ[k] V, (∀ a, E (toSec Z a) = e a) ∧
    ∀ {g f f'} {n : ℕ}, f ∈ sec Z g → f ∈ ψ.fil n → f' ∈ sec Z g → f' ∈ ψ.fil 0 → ψ.coeff 0 f' = 1 → τ ^ n ∣ E f := by
  obtain ⟨x, a⟩ := exists_around he
  refine (exists_sat (θ := 1) (fun s => (a s).1) (Ideal.one_notMem _)).imp fun E hE => ⟨hE, fun {g f f' n} p q p' q' one => ?_⟩
  obtain ⟨r, eq⟩ := (V.valuation_le_iff _ _).1 (o p q p' q' (one ▸ y.ideal.one_notMem)).2
  have scale {f} (m : f ∈ sec Z g) : (E f : K) = χ g * v f := scale_sections (x := x) (e := V.subtype.comp E) (v := v.toRingHom)
    (fun s n => by simpa [hE] using ((a s).1 n).ne_zero) (by simpa [hE] using hv) m
  rw [zpow_neg _ n, eq_inv_mul_iff_mul_eq₀ (zpow_ne_zero _ ne)] at eq
  exact ⟨r * E f', Subtype.ext (by simp [scale p, scale p', ← eq]; ring)⟩

include h

theorem mem_core (zero : residue V τ = 0) (m : (fibre he (IsScalarTower.toAlgHom k V (ResidueField V))).pt ∈ S) :
    (fibre he (IsScalarTower.toAlgHom k V (ResidueField V))).pt ∈ ψ.core := by_contra fun no => by
  obtain ⟨⟨g, f, p, q, no, f', p', q', one⟩, E, hE, d⟩ := And.intro (h.apart _ m no) (exists_dvd ne o he hv)
  obtain ⟨s, nz, a, -, e, i⟩ := exists_quot (x := fibre he (IsScalarTower.toAlgHom k V (ResidueField V))) (v := (IsScalarTower.toAlgHom k V _).comp E) (by simp [hE]) p
  exact no (i.2 ((div_eq_zero_iff.1 (e.symm.trans (by simpa [zero] using map_dvd (residue V) (d (n := 1) p q p' q' one)))).resolve_right nz))

theorem mem_sup {l : T.B.A →ₐ[k] V} (hl : T.B.irr.map l = ⊤) {J : Ideal V} (proper : J ≠ ⊤) (m : Matches ψ (Ideal.Quotient.mk J ∘ l) (Ideal.Quotient.mk J ∘ e)) (i) :
    l (T.π i) ∈ .span {τ ^ T.wt i} ⊔ J := by
  obtain ⟨⟨z, core, -, al, ae⟩, E, hE, d⟩ := And.intro (m.exists_centre hl he proper) (exists_dvd ne o he hv)
  obtain ⟨L, hL⟩ := exists_cone (Cut.Cone.unitForm_notMem core) al
  obtain ⟨j, m⟩ := Matches.sections (ψ := ψ) core (x := ψ.pt z) (l := (Ideal.Quotient.mk J).comp L) (e := (Ideal.Quotient.mk J).comp E)
    (fun s n => by simpa [hL] using (al s n).map (Ideal.Quotient.mk J)) (fun s n => by simpa [hE] using (ae s n).map (Ideal.Quotient.mk J)) (by convert m <;> ext <;> simp [hL, hE])
  obtain ⟨g, jets⟩ := h.jets (j + T.wt i + 1)
  obtain ⟨⟨f, p, jet, q, -⟩, f', p', -, q', one⟩ := And.intro (jets _ (by omega) _ (Cut.Cone.coord_mem i)) (jets 0 (by omega) 1 (SetLike.one_mem_graded _))
  obtain ⟨c, u, m⟩ := m g
  have := map_dvd (Ideal.Quotient.mk J) (d p q p' q' one)
  rw [show Ideal.Quotient.mk J (E f) = _ from m f p _ (tr_mono jet (by omega)), u.dvd_mul_left] at this
  rw [← Ideal.mem_quotient_iff_mem_sup, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton, ← hL, ← T.mul_coord, map_mul, map_mul]
  exact this.mul_left _

end IsSite

end ArthurParameters.Limit
