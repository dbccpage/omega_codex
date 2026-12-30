import Gln.ArtinConjecture.AllFields.CharacterSpaces.Completion
import Gln.ArtinConjecture.AllFields.RigidSpaces.Stalk.SerreNormality
noncomputable section
namespace ArtinAllFields.AdicCompletionLimits
open ArtinSoluble Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {O B R R' : Type}
  [CommRing O] [IsCoef p O] [CommRing B] [CommRing R] [CommRing R']

def sat (𝔟 J : Ideal R) : Ideal R where
  carrier := {r | ∃ k : ℕ, ∀ b ∈ 𝔟 ^ k, b * r ∈ J}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨k, h⟩ ⟨l, h'⟩ => ⟨k + l, fun b hb => by
    rw [mul_add]; exact add_mem (h b (Ideal.pow_le_pow_right (by omega) hb)) (h' b (Ideal.pow_le_pow_right (by omega) hb))⟩
  smul_mem' := fun c _ ⟨k, h⟩ => ⟨k, fun b hb => by rw [mul_smul_comm]; exact J.mul_mem_left c (h b hb)⟩

theorem le_sat (𝔟 J : Ideal R) : J ≤ sat 𝔟 J := fun _ h => ⟨0, fun b _ => J.mul_mem_left b h⟩
theorem mem_sat {𝔟 J : Ideal R} {r : R} : r ∈ sat 𝔟 J ↔ ∃ k : ℕ, 𝔟 ^ k ≤ Submodule.comap (LinearMap.mulRight R r) J := .rfl
theorem mem_sat_map {𝔟 : Ideal B} {g : B →+* R} {J : Ideal R} {r : R} : r ∈ sat (𝔟.map g) J ↔ ∃ k : ℕ, ∀ b ∈ 𝔟 ^ k, g b * r ∈ J := by
  simp only [mem_sat, ← Ideal.map_pow, Ideal.map_le_iff_le_comap]; rfl

theorem sat_map [IsNoetherianRing B] {g : B →+* R} (fl : g.Flat) (𝔟 J : Ideal B) : (sat 𝔟 J).map g = sat (𝔟.map g) (J.map g) := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun r ⟨k, h⟩ => mem_sat_map.2 ⟨k, fun b hb => map_mul g b r ▸ Ideal.mem_map_of_mem g (h b hb)⟩) fun r hr => ?_
  obtain ⟨k, hk⟩ := mem_sat_map.1 hr
  obtain ⟨_, ha, nz⟩ := Stalk.exists_mem_ideal_nonZeroDivisors (I := 𝔟.map (Ideal.Quotient.mk (sat 𝔟 J))) <| Ideal.Quotient.mk_surjective.forall.2 fun z hz =>
    Ideal.Quotient.eq_zero_iff_mem.2 <| mem_sat.2 <| Ideal.exists_pow_le_of_le_radical_of_fg (fun b hb => by
      obtain ⟨l, hl⟩ : z * b ∈ sat 𝔟 J := Ideal.Quotient.eq_zero_iff_mem.1 (hz _ (Ideal.mem_map_of_mem _ hb))
      exact ⟨l + 1, show b ^ (l + 1) * z ∈ J by rw [pow_succ, mul_assoc, mul_comm b]; exact hl _ (Ideal.pow_mem_pow hb l)⟩) (IsNoetherian.noetherian _)
  obtain ⟨b, hb, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 ha
  algebraize [g]
  refine FlatColon.mem (I := sat 𝔟 J) (a := b ^ k) (fun x hx => ?_) (Ideal.map_mono (le_sat 𝔟 J) (hk _ (Ideal.pow_mem_pow hb k)))
  rw [← Ideal.Quotient.eq_zero_iff_mem] at hx ⊢
  exact (pow_mem nz k).1 _ hx

def heckeAt (D : Ends E O) (x : Pt O (S.Tor N) R) (v : F.Prime) : Polynomial R := Classical.epsilon fun P =>
  ∀ (C : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] (q : R →+* C), D.IsPointOfLocus D.e₀ (x.map q) → D.hecke (x.map q) v = P.map q

open Classical in
@[irreducible] def _root_.ArtinAllFields.Ends.theory (D : Ends E O) : Theory E O where
  T x := extend (fun _ _ u => D.hat D.e₀ u) x
  sheet {_ S N _ _ _} x := extend (fun _ _ u => sat ((S.bdry O N).map u) (D.hat₀ D.e₀ u)) x
  hecke x v := if h : Nonempty (Fac x) then (heckeAt D h.some.u v).map h.some.g else 1

variable [IsLocalRing B] [IsLocalRing R] [IsLocalRing R']

structure IsPointOfTheory (D : Ends E O) (x : Pt O (S.Tor N) R) : Prop where
  near : S.Near x
  eq_bot : D.theory.T x = ⊥

variable {D : Ends E O} (h : D.AtLevel S N) {x : Pt O (S.Tor N) R} {g : R →+* R'} {w : Place p}
include h

theorem compat_hat : Compat fun B _ (u : Pt O (S.Tor N) B) => D.hat D.e₀ u := fun _ _ _ _ _ _ _ _ _ _ a b => h.hat_map _ a.near b.near

theorem sat_flat [IsNoetherianRing R] [IsNoetherianRing R'] (hx : IsUniv x) (hg : S.Near (x.map g)) (fl : (x.map g).Flat) :
    sat ((S.bdry O N).map (x.map g)) (D.hat₀ D.e₀ (x.map g)) = (sat ((S.bdry O N).map x) (D.hat₀ D.e₀ x)).map g := by
  simp only [sat_map (hx.flat hg fl), Ends.hat₀, h.hat_map _ hx.near hg, Ideal.map_sup, ideal_map]

theorem compat_sat_bdry_hat : Compat fun B _ (u : Pt O (S.Tor N) B) => sat ((S.bdry O N).map u) (D.hat₀ D.e₀ u) :=
  fun _ _ _ _ _ _ _ _ _ _ a b => sat_flat h a b.near b.isAdicCompletion.flat

theorem T_map (hx : S.Near x) (hg : S.Near (x.map g)) : D.theory.T (x.map g) = (D.theory.T x).map g := by
  unfold Ends.theory; exact (compat_hat h).map hx hg
theorem sheet_map (hx : S.Near x) (hg : S.Near (x.map g)) : D.theory.sheet (x.map g) = (D.theory.sheet x).map g := by
  unfold Ends.theory; exact (compat_sat_bdry_hat h).map hx hg

theorem T_eq_hat [IsNoetherianRing R] (hx : S.Near x) : D.theory.T x = D.hat D.e₀ x := by
  obtain ⟨B, _, _, _, u, g, _, hu, rfl⟩ := exists_fac hx
  unfold Ends.theory; exact ((compat_hat h).eq_map hu hx).trans (h.hat_map _ hu.near hx).symm
theorem T_eq [IsNoetherianRing R] (hx : S.Nil x) : D.theory.T x = D.T D.e₀ x := (T_eq_hat h (near_of_nil hx)).trans (h.hat_eq _ hx)

theorem sheet_eq_sat [IsNoetherianRing R] (hx : S.Near x) (fl : x.Flat) : D.theory.sheet x = sat ((S.bdry O N).map x) (D.hat₀ D.e₀ x) := by
  obtain ⟨B, _, _, _, u, g, _, hu, rfl⟩ := exists_fac hx
  unfold Ends.theory; exact ((compat_sat_bdry_hat h).eq_map hu hx).trans (sat_flat h hu hx fl).symm

theorem mem_sheet [IsNoetherianRing R] (hx : S.Near x) (fl : x.Flat) (r) :
    r ∈ D.theory.sheet x ↔ ∃ k : ℕ, ∀ b ∈ S.bdry O N ^ k, x b * r ∈ D.hat₀ D.e₀ x := by rw [sheet_eq_sat h hx fl, mem_sat_map]

theorem T_le_sheet (hx : S.Near x) : D.theory.T x ≤ D.theory.sheet x := by
  obtain ⟨B, _, _, _, u, g, _, hu, rfl⟩ := exists_fac hx
  rw [T_map h hu.near hx, sheet_map h hu.near hx, T_eq_hat h hu.near, sheet_eq_sat h hu.near hu.isAdicCompletion.flat]
  exact Ideal.map_mono (le_sup_left.trans (le_sat _ _))

theorem onT (hx : D.theory.IsPointOfSheet x) : IsPointOfTheory D x := ⟨hx.near, le_bot_iff.1 ((T_le_sheet h hx.near).trans hx.eq_bot.le)⟩
theorem IsPointOfTheory.map (hx : IsPointOfTheory D x) (hg : S.Near (x.map g)) : IsPointOfTheory D (x.map g) := ⟨hg, by rw [T_map h hx.1 hg, hx.2, Ideal.map_bot]⟩
theorem isPointOfTheory_of_map (hx : S.Near x) (i : Function.Injective g) (hg : IsPointOfTheory D (x.map g)) : IsPointOfTheory D x :=
  ⟨hx, (Ideal.map_eq_bot_iff_of_injective i).1 ((T_map h hx hg.1).symm.trans hg.2)⟩

theorem on_map_iff_of_isArtinianRing [IsArtinianRing R'] (hx : S.Near x) (q : R →+* R') [IsLocalHom q] : D.IsPointOfLocus D.e₀ (x.map q) ↔ (D.theory.T x).map q = ⊥ := by
  rw [← T_map h hx (near_map hx q), T_eq h (nil_map hx.seed q)]
  exact ⟨Ends.IsPointOfLocus.eq_bot, Ends.IsPointOfLocus.mk (nil_map hx.seed q)⟩
theorem IsPointOfTheory.art [IsArtinianRing R'] (hx : IsPointOfTheory D x) (q : R →+* R') [IsLocalHom q] : D.IsPointOfLocus D.e₀ (x.map q) := by
  rw [on_map_iff_of_isArtinianRing h hx.1, hx.2, Ideal.map_bot]

theorem heckeAt_spec [IsNoetherianRing R] [IsArtinianRing R'] (hx : S.Near x) (hg : D.IsPointOfLocus D.e₀ (x.map g)) (hw : w ∉ S) :
    (heckeAt D x (F.prime w)).map g = D.hecke (x.map g) (F.prime w) := (Classical.epsilon_spec (h.exists_hecke hx hw) R' g hg).symm

theorem hecke_univ (hx : IsUniv x) (hg : IsPointOfTheory D (x.map g)) (hw : w ∉ S) : D.theory.hecke (x.map g) (F.prime w) = (heckeAt D x (F.prime w)).map g := by
  unfold Ends.theory
  refine (dif_pos (nonempty_fac hg.1)).trans ?_
  generalize (nonempty_fac hg.1).some = c
  have ex := hx.toFac hg.1 c
  obtain @⟨B, _, _, u, j, hu, _, _⟩ := c
  obtain ⟨k, rfl, rfl⟩ : ∃ k : R →+* B, u = x.map k ∧ j.comp k = g := ex
  have := hx.isAdicCompletion.noetherian
  have := hu.isAdicCompletion.noetherian
  have le := (Ideal.map_eq_bot_iff_le_ker j).1 ((T_map h hu.near hg.1).symm.trans hg.2)
  show (heckeAt D (x.map k) _).map j = _
  ext i
  rw [← Polynomial.map_map, Polynomial.coeff_map, Polynomial.coeff_map]
  refine (RingHom.sub_mem_ker_iff j).1 (le (mem_of_forall_artinian_map_eq_zero₂ fun C _ _ _ q _ z => ?_))
  have o := (on_map_iff_of_isArtinianRing h hu.near q).2 ((Ideal.map_eq_bot_iff_le_ker q).2 z)
  rw [map_sub, ← Polynomial.coeff_map, ← Polynomial.coeff_map, Polynomial.map_map, heckeAt_spec h hu.near o hw,
    heckeAt_spec h (g := q.comp k) hx.near o hw, Pt.map_map, sub_self]

theorem hecke_map (hx : S.Near x) (hg : IsPointOfTheory D (x.map g)) (hw : w ∉ S) : D.theory.hecke (x.map g) (F.prime w) = (D.theory.hecke x (F.prime w)).map g := by
  obtain ⟨c, e⟩ : ∃ c : Fac x, D.theory.hecke x (F.prime w) = (heckeAt D c.u (F.prime w)).map c.g := by
    unfold Ends.theory; exact ⟨_, dif_pos (nonempty_fac hx)⟩
  have e' : x.map g = c.u.map (g.comp c.g) := congrArg (·.map g) c.eq
  rw [e, Polynomial.map_map, e', hecke_univ h c.univ (e' ▸ hg) hw]

theorem hecke_eq [IsNoetherianRing R] (hx : D.IsPointOfLocus D.e₀ x) (hw : w ∉ S) : D.theory.hecke x (F.prime w) = D.hecke x (F.prime w) := by
  have o : IsPointOfTheory D x := ⟨near_of_nil hx.nil, (T_eq h hx.nil).trans hx.eq_bot⟩
  obtain ⟨B, _, _, _, u, g, _, hu, rfl⟩ := exists_fac o.1
  refine polynomial_eq_of_artinian_localHom fun C _ _ _ q _ => ?_
  rw [hecke_univ h hu o hw, ← h.hecke_map _ q hx.nil (o.art h q) w hw, Polynomial.map_map]
  exact heckeAt_spec h hu.near (o.art h q) hw

theorem IsPointOfTheory.hecke [IsArtinianRing R'] (hx : IsPointOfTheory D x) (q : R →+* R') [IsLocalHom q] (hw : w ∉ S) :
    D.hecke (x.map q) (F.prime w) = (D.theory.hecke x (F.prime w)).map q := by
  rw [← hecke_eq h (hx.art h q) hw, hecke_map h hx.1 (hx.map h (near_map hx.1 q)) hw]

end ArtinAllFields.AdicCompletionLimits
