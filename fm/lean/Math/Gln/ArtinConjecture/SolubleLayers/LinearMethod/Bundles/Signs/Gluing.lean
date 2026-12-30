import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Signs.AnticyclotomicSystem
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Signs.GaloisDimension
namespace ArtinSoluble.L.LagrangianBundles.LagrangianSigns
open Charts Function Module
open R.Setting hiding branch
variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {X : R.SliceRing p D.d} {κ A : Type} [Field κ] [CommRing A] [Algebra κ A]
  [Algebra (Iwasawa X.Λbar D.Γ) κ] {F : Forms D κ} {w w₀ : Lifts D κ} {lam : ℤ_[p]ˣ} {B : D.Layer} {Q Q₀ : Finset D.Probe}
  {𝓕 : Ultrafilter D.Probe} {𝓖 : Filter D.Probe} {x : D.W}

variable (X F w w₀ lam) in
structure Hyp : Prop where
  inj : Injective (algebraMap (Iwasawa X.Λbar D.Γ) κ)
  truth : ∀ {B : D.Layer} {Q}, B.IsAnticyclotomic₂ → Suf X B Q → IsTrue X B Q F w₀
  lift : ∀ {B : D.Layer} {Q}, B.IsAnticyclotomic₂ → Suf X B Q → Solves B Q F lam w ∧
    ∀ t (A : Type) [CommRing A] (f : κ →+* A) η, HasBlock lam (F.blk B Q t) (space (w B Q t)) f η

variable (w w₀ 𝓕 Q₀) in
def Serves (b t : Bool) (δ : D.Probe ⊕ D.Probe → ℤˣ) : Prop :=
  (∀ᶠ q in 𝓕, δ (.inr q) = 1) ∧ ∀ Q, Above Q₀ Q → ∀ v ∈ branch w b t Q, sg δ v ∈ branch w₀ b t Q

theorem br_pow_expOf (b g) : br A B b g ^ expOf lam B = br A B b g := by
  obtain ⟨_, -, o, -⟩ := R.Relabel.exp_spec ⟨lam, 1, 1⟩ B
  cases b <;> rcases Int.units_eq_one_or (B.ωGal g) with e | e <;> simp [e, expOf, o.neg_one_pow]

theorem pow_one_exp (g : B.Gal) : g ^ expOf 1 B = g := by
  obtain ⟨_, k, o, d, -⟩ := R.Relabel.exp_spec ⟨1, 1, 1⟩ B
  simpa using R.Relabel.zpow_congr_odd (D := D) ⟨1, 1, 1⟩ (m := expOf 1 B) (k g) o.natCast odd_one (by simpa [expOf] using d) (by simp)

theorem new (gen : D.Generic X x 𝓖) (Q) (g : Above Q₀ Q) : ∀ᶠ q in 𝓖, q ∉ Q ∧ Above Q₀ (insert q Q) := by
  filter_upwards [open R.Moduli in eventually_insert gen g.2, (Filter.eventually_all_finset Q).2 fun q _ => gen.notMem (q.w.isPrimeSet_prime _)] with q a b
  exact ⟨fun m => b q m (Place.mem_prime_self _ _), g.1.trans (Q.subset_insert q), a⟩

namespace Hyp
variable (H : Hyp X F w w₀ lam)
include H

theorem charP : CharP κ p := charP_of_injective_algebraMap H.inj p

theorem two_ne : (2 : κ) ≠ 0 := have := H.charP; Ring.two_ne_zero (by rw [ringChar.eq κ p]; exact D.p_ne_two)

theorem phi_eq (a : B.IsAnticyclotomic₂) (s : Suf X B Q) (t) (x : Q → κ) : phi (w₀ B Q t) (x ∘ Prod.fst) = phi (w B Q t) (x ∘ Prod.fst) := by
  simp only [phi, (H.lift a s).1.form, comp, (H.truth a s).scale]

theorem fine₀ (a : B.IsAnticyclotomic₂) : Fine X w₀ B := ⟨a, fun s => ⟨_, _, (H.truth a s).solves⟩, fun s s' le t =>
  ((H.truth a s').ne_zero t _ le s).imp fun x h => ⟨h.1, ((H.truth a s').scale t x).trans_ne h.2⟩⟩

theorem fine (a : B.IsAnticyclotomic₂) : Fine X w B := ⟨a, fun s => ⟨_, _, (H.lift a s).1⟩, fun s s' => by simpa only [H.phi_eq a s'] using (H.fine₀ a).ne s s'⟩

section
variable (gen : D.Generic X x 𝓖) (le : 𝓕 ≤ 𝓖)
include gen le

theorem seen (s : Suf X ⊤ Q₀) (b) : Seen (Above Q₀) 𝓕 fun Q => branch w₀ b true Q ⊔ branch w₀ b false Q := fun Q g u ne => le <| by
  have a := Layer.isAnticyclotomic_top (D := D)
  filter_upwards [new gen Q g, seen_true H.inj gen (g.suf a s) (u := emb (br κ ⊤ b) u) fun e => ne (funext fun k => by
    have := congrFun e (k.map (·, 1) (·, 1)); cases k <;> simpa)] with q ⟨_, g⟩ k y m s0 f0 e
  choose _ _ bas using (H.fine₀ a).bas (g.suf a s)
  refine k (emb (br κ ⊤ b) y) (((H.truth a (g.suf a s)).flag true).le ?_) (fun z e => ?_) (by subst e; ext (k | k) <;> rfl)
  · exact sup_le ((bas _).eig.trans_le (Submodule.comap_mono le_sup_left)) ((bas _).eig.trans_le (Submodule.comap_mono le_sup_right)) m
  · simp [show z.1 = last q Q from Subtype.ext e, s0, f0]

theorem one (a : B.IsAnticyclotomic₂) (s : Suf X B Q₀) (π : A →ₐ[κ] κ) (loc : ∀ x, π x ≠ 0 → IsUnit x) (η : B.Gal →* A) {b}
    (e : ∀ g, π (η g) = br κ B b g) (t) : ∃ δ, Serves w w₀ Q₀ 𝓕 b t δ ∧
      ∀ Q, Above Q₀ Q → ∀ v ∈ blk (space (w B Q t)) η, sg δ v ∈ blk (space (w₀ B Q t)) (η ^ expOf lam B) := by
  have red : ∀ Q, Above Q₀ Q → ∀ v ∈ blk (space (w₀ B Q t)) (η ^ expOf lam B), π ∘ v ∈ branch w₀ b t Q := fun Q g v m =>
    ((H.fine₀ a).red (g.suf a s) t (H.fine₀ Layer.isAnticyclotomic_top) π (by simp [e, br_pow_expOf])).2 ⟨v, m, rfl⟩
  obtain ⟨δ, o, k⟩ := exists_signs (fun Q g => le (new gen Q g)) π.toRingHom loc H.two_ne ((H.fine a).sys s t η π.toRingHom loc)
    ((H.fine₀ a).sys s t (η ^ expOf lam B) π.toRingHom loc) (Q₀ := Q₀) ⟨subset_rfl, s.splits.mono le_top⟩ (fun _ => And.left)
    (fun g g' => ⟨Finset.subset_inter g.1 g'.1, fun q a r b => g.2.1 q (Finset.inter_subset_left a) r (Finset.inter_subset_left b),
      fun q a => g.2.2 q (Finset.inter_subset_left a)⟩) (H.seen gen le (s.of_le le_top) b)
    (fun Q g v m => by cases t; exacts [Submodule.mem_sup_right (red Q g v m), Submodule.mem_sup_left (red Q g v m)]) fun Q g => by
    replace s := g.suf a s
    obtain ⟨_, v, k⟩ := (H.fine a).bas s t
    obtain ⟨_, v₀, k₀⟩ := (H.fine₀ a).bas s t
    have := (H.truth a s).block t A (algebraMap κ A) (η ^ expOf lam B) v₀ k₀.mem
    simp only [← map_pow, pow_one_exp] at this
    rw [k.blk_eq, k₀.blk_eq]
    exact same_minors (((H.truth a s).blk_ne t (br κ B b)).imp fun J n => loc _ (by simpa [e, br_pow_expOf] using n))
      ((k.exists_ne η π.toRingHom).imp fun _ => loc _) ((H.lift a s).2 t A (algebraMap κ A) η v k.mem) this
  refine ⟨δ, ⟨o, fun Q g u hu => ?_⟩, k⟩
  obtain ⟨v, m, rfl⟩ := ((H.fine a).red (g.suf a s) t (H.fine Layer.isAnticyclotomic_top) π e).1 hu
  convert red Q g _ (k Q g v m) using 1
  ext; simp

theorem agree (s : Suf X ⊤ Q₀) {δ ε : Bool → _} (hδ : ∀ b, Serves w w₀ Q₀ 𝓕 b true (δ b)) (hε : ∀ b, Serves w w₀ Q₀ 𝓕 b false (ε b))
    (g : Above Q₀ Q) (b) (k : Q ⊕ Q) : ε b (two (·.1) k) = δ b (two (·.1) k) := by
  have a := Layer.isAnticyclotomic_top (D := D)
  refine (eq_inv_of_mul_eq_one_left (signs_eq_one (V := branch w₀) (r := Layer.r (D := D) ⊤) (fun Q g => le (new gen Q g)) H.two_ne
    (fun b t => (H.fine₀ a).sys s t _ (.id κ) fun _ => Ne.isUnit) (H.seen gen le s) (fun b => ε b * δ b)
    (fun b => ((hδ b).1.and (hε b).1).mono fun q h => by simp [h]) (fun Q g => ?_) (fun Q g => ?_) g b k)).trans (Int.units_inv_eq_self _)
  · have := (H.fine₀ a).rank H.two_ne (g.suf a s)
    rw [(H.truth a (g.suf a s)).flag, finrank_true H.inj (g.suf a s)] at this
    omega
  have x := (H.fine a).rank H.two_ne (g.suf a s)
  have y := (H.lift a (g.suf a s)).1.rank
  refine le_trans (by omega) (Nat.add_le_add_right (Finset.sum_le_sum (f := fun b => finrank κ ↥(branch w b true Q ⊓ branch w b false Q)) fun b _ => ?_) _)
  refine (Submodule.equivMapOfInjective _ (sg_involutive (δ b)).injective _).finrank_eq.trans_le (Submodule.finrank_mono ?_)
  rintro _ ⟨v, m, rfl⟩
  exact Submodule.mem_inf.2 ⟨(hδ b).2 Q g v m.1, by rw [Submodule.mem_comap, ← signAction_signAction, sg_involutive]; exact (hε b).2 Q g v m.2⟩

theorem unique (s : Suf X ⊤ Q₀) (b) : ∃ ε : _ → ℤˣ, ∀ t δ, Serves w w₀ Q₀ 𝓕 b t δ → ∀ Q, Above Q₀ Q → ∀ k : Q ⊕ Q, δ (two (·.1) k) = ε (two (·.1) k) := by
  choose ε h _ using fun t b => H.one gen le Layer.isAnticyclotomic_top s (.id κ κ) (fun _ => Ne.isUnit) (br κ ⊤ b) (b := b) (fun _ => rfl) t
  refine ⟨ε true b, fun t δ hδ Q g k => ?_⟩
  have := (forall_update_iff (ε t) (Serves w w₀ Q₀ 𝓕 · t)).2 ⟨hδ, fun b _ => h t b⟩
  cases t
  · simpa using H.agree gen le s (h _) this g b k
  · simpa using (H.agree gen le s this (h _) g b k).symm.trans (H.agree gen le s (h _) (h _) g b k)
end

theorem all (b) : ∃ δ, ∀ (B : D.Layer) Q, B.IsAnticyclotomic₂ → Suf X B Q → ∀ (A : Type) [CommRing A] [Algebra κ A] (π : A →ₐ[κ] κ), (∀ x, π x ≠ 0 → IsUnit x) →
    ∀ η : B.Gal →* A, (∀ g, π (η g) = br κ B b g) → ∀ t, ∀ v ∈ blk (space (w B Q t)) η, sg δ v ∈ blk (space (w₀ B Q t)) (η ^ expOf lam B) := by
  let S (B : D.Layer) (Q : Finset D.Probe) : Set (Q ⊕ Q → ℤˣ) := {δ | ∀ (A : Type) [CommRing A] [Algebra κ A] (π : A →ₐ[κ] κ), (∀ x, π x ≠ 0 → IsUnit x) →
    ∀ η : B.Gal →* A, (∀ g, π (η g) = br κ B b g) → ∀ t, ∀ v ∈ blk (space (w B Q t)) η,
      mono id (fun k => ((δ k : ℤ) : A)) v ∈ blk (space (w₀ B Q t)) (η ^ expOf lam B)}
  suffices (⋂ i : {i : D.Layer × Finset D.Probe // i.1.IsAnticyclotomic₂ ∧ Suf X i.1 i.2}, (fun (δ : D.Probe ⊕ D.Probe → ℤˣ) k => δ (two (·.1) k)) ⁻¹' S i.1.1 i.1.2).Nonempty by
    obtain ⟨δ, h⟩ := this
    rw [Set.mem_iInter] at h
    exact ⟨δ, fun B Q a s => h ⟨(B, Q), a, s⟩⟩
  refine CompactSpace.iInter_nonempty (fun i => (isClosed_discrete _).preimage (by fun_prop)) fun I => ?_
  obtain ⟨x, 𝓖, gen, -⟩ := (memOpenSet_bot (D := D) (X := X)).exists_generic
  obtain ⟨𝓕, le⟩ := Filter.exists_ultrafilter_iff.2 gen.neBot
  obtain ⟨Q₀, -, fresh, s⟩ := gen.exists_sufficient (L := I.inf (·.1.1)) (Q₀ := ∅) memOpenSet_bot
    ((Filter.eventually_all_finset I).2 fun i _ => open R.Moduli in eventually_insert gen i.2.2.splits) (fun q _ => simple_bot q) ⟨by simp, by simp⟩ (by simp)
  obtain ⟨ε, hε⟩ := H.unique gen le (s.of_le le_top) b
  refine ⟨ε, Set.mem_iInter₂.2 ?_⟩
  rintro ⟨⟨B, Q⟩, a : B.IsAnticyclotomic₂, sQ : Suf X B Q⟩ m A _ _ π loc η e t u hu
  have g : Above Q₀ (Q₀ ∪ Q) := by
    refine ⟨Finset.subset_union_left, ?_, fun q _ => q.split_of_isAnticyclotomic Layer.isAnticyclotomic_top⟩
    simp only [Finset.mem_union]
    rintro q (x | x) r (y | y)
    exacts [s.splits.1 q x r y, (fresh q x _ m).1 q (by simp) r (by simp [y]), (fresh r y _ m).1 q (by simp [x]) r (by simp), sQ.splits.1 q x r y]
  replace s : Suf X B Q₀ := s.of_le (Finset.inf_le m)
  obtain ⟨δ, hδ, k⟩ := H.one gen le a s π loc η e t
  obtain ⟨v, hv, unr, rfl⟩ := ((H.fine a).drops sQ t η (g.suf a s) Finset.subset_union_right).lift u hu
  have := ((H.fine₀ a).drops sQ t _ (g.suf a s) Finset.subset_union_right).mem _ (k _ g v hv) fun q n => by simp [unr q n]
  simp only [sg, hε t δ hδ _ g] at this
  convert this using 1
  ext (k | k) <;> rfl

end Hyp
end ArtinSoluble.L.LagrangianBundles.LagrangianSigns
