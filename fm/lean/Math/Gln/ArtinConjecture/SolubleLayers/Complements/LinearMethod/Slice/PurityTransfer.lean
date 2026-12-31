import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.Purity
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Purity.Model.Main
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Purity.Model.Point
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Purity.Transfer.Defs
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Purity.Transfer.Point
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Purity.Transfer.Neighbourhood
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Purity.Transfer.Site
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Purity.Transfer.Torus
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Slice.GaussianDefs
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Purity₂.Tr
open SliceTheory SliceTheory.Can Filter Function
open G (rk deg)
open G.Can (BundledLayer)
variable {p : ℕ} [Fact p.Prime] {C : Type} [NontriviallyNormedField C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [CompleteSpace C] {D : Setting p}
  {X : R.Slice D.toR} [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] {V : Fam.Values D.B D.basic} {𝔏 : Multivectors.Locals p}
  [IsAlgClosed C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsScalarTower ℚ_[p] (PadicAlgCl p) C] [NormedAlgebra (Ultra ℂ_[p]) C]
  [IsScalarTower ℂ_[p] (Ultra ℂ_[p]) C] {Q : Finset D.Probe} {𝒯 : Fam.Tower D X.Λ}

variable [Fam.IsIso D.B]

variable (hM : (Meas.of 𝒯 V).Laws) (am : (Meas.of 𝒯 V).Ample) (hV : V.Laws) (mv : Mod.HasMultivector₂ C V 𝔏) (prim : Fam.Prim D V (𝒯.forms (Z.reached_K _)))
  (mu : ∃ ζ : X.Λ, IsPrimitiveRoot ζ p)
include hM am hV mv prim mu

theorem main (B : BundledLayer D.toR) (sp : B.Splits Q) (en : G.enough (rk D.toR D.K) ≤ Q.card) : ∃ N ≤ B.U, ∀ᶠ T : SliceModulus D in atTop, ∀ b ≠ 0,
    (∃ (y : Fam.Pt p X.Λ) (P : Mod.Point V 𝔏 (Mod.toC C y.C)), y.f b ≠ 0 ∧ GaussAt 𝒯 P T (sp.mono B.le_K) N) ∧
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Uncountable Ω) (x : Pt X Ω), x.T = T ∧ x.IsFull Q ∧
      StablePair (rk D.toR D.K) (rk D.toR B.U) Prod.fst (Set.range fun g : B.Gal => (Equiv.refl Q).prodCongr (.mulLeft g))
        ((Meas.of 𝒯 V).BaseFieldPolynomials false x Q) ((Meas.of 𝒯 V).LayerPolynomials B x Q) := by
  have s : (BundledLayer.K D.toR).Splits Q := sp.mono B.le_K
  obtain ⟨L, sf, sL, lB⟩ : ∃ L : D.Layer, L.Safe ∧ L.Splits Q ∧ L.U ≤ B.U := by
    rcases B.is with e | ⟨L, sf, e⟩
    exacts [⟨⊤, R.Setting.Layer.safe_top, splits_top sp, e ▸ R.Setting.Layer.le_K _⟩, ⟨L, sf, ⟨sp.distinct, e ▸ sp.split⟩, e.ge⟩]
  obtain ⟨M, N, ax⟩ := exists_aux sf sL
  have le : N.U ≤ B.U := le_trans (ax.le.trans ax.leL) lB
  have lw (q : Q) : (lnK Q q).w = q.1.w := one_smul (𝔾 p) _
  have oB := above_K sp
  have oK : Above D.K D.K (lnK Q) (lnK Q) id := ⟨⟨oB.lower, oB.lower, fun _ => Place.mem_prime_self _ _, fun i _ m => ⟨i, m⟩⟩, fun _ => rfl⟩
  obtain ⟨_, Wω, π, o₁⟩ := exists_above (L := .K) (L' := .Kω) (Fld.le_K _) oB.lower
  obtain ⟨k, W, πω, o₂⟩ := exists_above (L := .Kω) (L' := .of (lay ax.safe)) (le_top (a := N)) o₁.upper
  have oN := above_trans (Fld.le_K .Kω) o₁ o₂
  obtain ⟨T₁, seen⟩ := hM.exists_seen am ax sL en oN o₂
  obtain ⟨T₂, wide⟩ := Mod.exists_wide_modulus D ax.safe
  refine ⟨N.U, le, ?_⟩
  filter_upwards [eventually_ge_atTop T₁, eventually_ge_atTop T₂, eventually_gives Q ax.safe] with T l₁ l₂ gv b b₀
  obtain ⟨n, E, γ, hγ, max, full⟩ := exists_torus X T Q
  obtain ⟨Ω, _, _, _, j, inj⟩ := exists_big (E.𝔸 X.Λ)
  let x : Pt X (E.𝔸 X.Λ) := ⟨T, Edge.map hγ (.id X.Λ)⟩
  have co := near_of_full full j inj
  have : CharZero Ω := charZero_of_injective_ringHom co
  have near : (x.map j).Near := fun a n => Ne.isUnit fun e => n ((map_eq_zero_iff _ co).1 e ▸ zero_mem _)
  have full' : (x.map j).IsFull Q := ⟨fun q m => (congrArg j (full.thru q m)).trans (map_one j),
    fun G _ _ _ _ E γ h k a e => full.ker G E γ h k a ((map_eq_zero_iff j inj).1 e)⟩
  have at_ : ∀ {κ : Type} (L : Fld D) {W : κ → PlaceAboveAuxiliaryPrime D} {π}, N.U ≤ L.U → Above D.K L.U (lnK Q) W π → At false L x 1 W := fun L W π l o =>
    ⟨nofun, fun w n => le_trans (gv.unram w n) l, ⟨1, 0, by simp, by simp⟩, fun i => full.thru _ (o.fst i ▸ (π i).2), o.upper⟩
  have aK := at_ .K N.le_K oK; have aB := at_ (.of B) le oB; have aN := at_ (.of (lay ax.safe)) le_rfl oN
  have eK := A_eq hM aK j inj near; have eB := A_eq hM aB j inj near
  have dK (w) : deg D.K D.K w = 1 := Subgroup.relIndex_eq_one.2 inf_le_right
  have dB (z) : deg D.K B.U (layerLine B Q z).w = 1 := Subgroup.relIndex_eq_one.2 (sp.split' (B.place_mem_primesUnderProbes z))
  simp only [dK, dB, Nat.cast_one, Finset.prod_const_one, div_one] at eK eB
  let u : Bool × (Finset Q ⊕ Finset (Q × B.Gal) ⊕ Finset (Fin k)) → E.𝔸 X.Λ := fun a =>
    a.2.elim (ld (.of 𝒯 V) .K x (lnK Q) a.1) (Sum.elim (ld (.of 𝒯 V) (.of B) x (layerLine B Q) a.1) (ld (.of 𝒯 V) (.of (lay ax.safe)) x W a.1))
  have g := (seen_gen C (fun a => j (u a)) (fun t J => (t, .inl J)) (fun t J => (t, .inr (.inr J)))
    (seen_of_smul eK (A_eq hM aN j inj near) (seen Ω (x.map j) l₁ full'))).and
    (stable_gen C (rk D.toR D.K) (rk D.toR B.U) Prod.fst (Set.range fun g : B.Gal => (Equiv.refl Q).prodCongr (.mulLeft g)) (fun a => j (u a))
      (fun t J => (t, .inl J)) fun t J => (t, .inr (.inl J)))
  rw [gen_map j inj] at g
  obtain ⟨b', b₁, g⟩ := general g
  obtain ⟨y, P, ne, eW, isAt⟩ := Mod.exists_point hV mv 𝒯 prim mu N (mul_ne_zero b₀ b₁)
  rw [map_mul] at ne
  have hι := (P.mv P.admissible_K false).point
  obtain ⟨χ₁, half⟩ := exists_half C T
  have obj583 := (isAt _ (Fld.z (.of (lay ax.safe))) le_rfl).ok
  have w (L : Fld D) (l : N.U ≤ L.U) : P.Wide L.U.toSubgroup T.S := P.wide_mono (eW ▸ wide) obj583 (isAt _ L.z l).ok l l₂
  have sK := shows_leadingForm s half gv hγ max.one (L := .K) N.le_K (isAt _ _ N.le_K) (w _ N.le_K) oK (thru hM aK j inj near)
  have sB := shows_leadingForm s half gv hγ max.one (L := .of B) le (isAt _ _ le) (w _ le) oB (thru hM aB j inj near)
  have sN := shows_leadingForm s half gv hγ max.one (L := .of (lay ax.safe)) le_rfl (isAt _ _ le_rfl) (w _ le_rfl) oN (thru hM aN j inj near)
  obtain ⟨z, oz, nz, g⟩ := g y _ (right_ne_zero_of_mul ne) hι (by rintro ⟨t, J | J | J⟩; exacts [sK.isOver t J, sB.isOver t J, sN.isOver t J])
  obtain ⟨ρ, cov, meet⟩ := exists_rows P (le_refl D.K); obtain ⟨ρ', cov', -⟩ := exists_rows P B.le_K
  have key : ∀ᶠ θ : Disc p C (Fin n) in E.near C, E.val (Mod.toC C y.C) z θ ≠ 0 ∧ IsNonzeroOverAllFields (χ₁ * θ.comp γ) →
      ∃ h, (site P T s).Sees N.U.toSubgroup (⇑(χ₁ * θ.comp γ : Chars (Cl D.K.toSubgroup T.S) C) ∘ cl D.K.toSubgroup T.S) h ∧
        ((site P T s).Pairs N.U.toSubgroup (⇑(χ₁ * θ.comp γ : Chars (Cl D.K.toSubgroup T.S) C) ∘ cl D.K.toSubgroup T.S) h →
          StablePair (rk D.toR D.K) (rk D.toR B.U) Prod.fst (Set.range fun g : B.Gal => (Equiv.refl Q).prodCongr (.mulLeft g))
            ((Meas.of 𝒯 V).BaseFieldPolynomials false (x.map j) Q) ((Meas.of 𝒯 V).LayerPolynomials B (x.map j) Q)) := by
    filter_upwards [g, sK.shows, sB.shows, sN.shows, (hγ.tendsto (C := C)).eventually ((Edge.tendsto_mul _ χ₁).eventually
      (eventually_all.2 (P.E.exists_stable 𝔏 (P.isBlk P.admissible_K) T.S N.U)))] with θ g sK sB sN st nz
    choose h inv off st using st
    simp only [one_mul] at st
    simp only [show ∀ q, mk (lnK Q q) = q.1.toMarked from fun _ => one_smul (𝔾 p) _] at sK
    have onE (r) (n : h true r ≠ h false r) : r.g ∈ D.B.E₀ := by_contra fun m => n ((off _ r m).trans (off _ r m).symm)
    refine ⟨h, ⟨?_, _, ρ, ?_, ?_, _, Fin k, inferInstance, _, inferInstance, inferInstance, fun i => mk (Wω i), _, _, _, _, _, ?_, ?_, ?_, ?_, sN nz.2 h st, (g nz.1).1⟩,
      fun pr => stable_smul eK eB ((g nz.1).2 (pr _ le (isAt _ (Fld.z (.of B)) le).ok ?_ _ _ _ _ _ _ _ _ ρ ρ' ?_ (fun r n => cov' r (onE r n)) ?_ ?_ ?_ (sB nz.2 h st)))⟩
    all_goals simp only [P.K_eq, P.Kω_eq]
    exacts [inv, fun r n => cov r (onE r n), meet, reps P s (Fld.le_K .Kω) o₁, fun i => (by rw [← lw]; exact oN.mem i), o₂.mem, sK nz.2 h st, ⟨B.gal.1, B.gal.2⟩, fun r n => cov r (onE r n), fun i => (by rw [← lw]; exact oB.mem i),
      Set.forall_mem_range.2 fun g => ⟨B.lift g, (B.lift g).2, fun z => (sp.smul_mem _ z _).2 (by simp [Prod.map])⟩, sK nz.2 h st]
  obtain ⟨θ₀, dense⟩ := max.exists_dense E hι ((algebraMap (Ultra ℂ_[p]) C).injective.comp Subtype.val_injective) oz nz χ₁ key
  have a := aux P s ax gv obj583 (w (.of (lay ax.safe)) le_rfl)
  have t := site_thru s half hM (isAt _ _ N.le_K) (w .K N.le_K)
  obtain ⟨θ, m, pr⟩ := Site.exists_pairs a t (max.full P s) dense fun θ m => (m.1 m.2).imp fun _ => And.left
  obtain ⟨h, sees, fin⟩ := m.1 m.2
  exact ⟨⟨y, P, left_ne_zero_of_mul ne, eW, isAt, a.toFld, n, γ, χ₁, max, half, t, fun L l ok κ _ _ w r =>
    Site.gauss a t (max.full P s) dense (fun θ m => (m.1 m.2).imp fun _ => And.left) l ok r⟩, Ω, _, ‹_›, ‹_›, x.map j, rfl, full', fin (pr h sees)⟩

theorem pure : (Meas.of 𝒯 V).Pure := fun B Q sp en T => by
  obtain ⟨N, -, h⟩ := main hM am hV mv prim mu B sp en
  have : Nonempty (SliceModulus D) := ⟨T⟩
  obtain ⟨T', h, le⟩ := (h.and (eventually_ge_atTop T)).exists
  obtain ⟨Ω, a, b, c, x, rfl, r⟩ := (h 1 one_ne_zero).2
  exact ⟨Ω, a, b, c, x, le, r⟩

end ArtinSoluble.L.Purity₂.Tr
