import Gln.GaussianModel.FiniteCovers.ApproximateModules.Submodules
import Gln.GaussianModel.Foundations.Nullstellensatz.Imaginaries.TwoImitations
import Gln.GaussianModel.Foundations.Nullstellensatz.Spectral.Main

noncomputable section
namespace FiniteCoverTheory.ApproximateModules
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz GaussianFoundations.Nullstellensatz.Spectrum Lin.Sub Set Equiv Filter
open GaussianFoundations.Nullstellensatz.Imaginaries (Hide)
open GaussianFoundations.Nullstellensatz.Imaginaries.Hide (out out_perm)

variable {F : Lin} [Tensor F] {J ι κ : Type} [Finite ι] [Finite κ] {R S T : Set Site} {A : J → F.Sub Unit} {u : Site ↪ Site}

theorem Members.thin_pow (h : Members R T A) (a) {X : F.Sub ι} (o : On Tᶜ X) : rk ((A a).pow ι ⊓ X) ≤ rk (A a) * rk X := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, (∀ x ∈ X, ∀ i ∉ s, x i = 0) → rk ((A a).pow ι ⊓ X) ≤ rk (A a) * rk X from this .univ (by simp)
  intro s
  induction s using Finset.induction generalizing X with
  | empty => exact fun z => by simp [show X = ⊥ from bot_unique fun x m => funext fun i => z x m i (by simp), rk_bot]
  | insert b s _ ih =>
    intro z
    let f : Mat ι Unit := .pull fun _ => b
    have k := ih (X := X ⊓ ker f) (by in_class) fun x m i n => by
      have := z x m.1 i; have : x b = 0 := by simpa [f, funext_iff] using Lin.Sub.mem_comap.1 m.2
      grind
    have l : ((A a).pow ι ⊓ X).map f ≤ A a ⊓ X.map f := by
      rintro _ ⟨x, m, rfl⟩; exact ⟨by simpa [f] using Lin.Sub.mem_pow.1 m.1 b, x, m.2, rfl⟩
    rw [← rk_exact f X, ← rk_exact f (_ ⊓ X), inf_assoc]
    linarith [rk_mono l, h.thin a (X := X.map f) (by in_class)]

theorem rk_pow_tens {L : Lin} [Ranked L] (Y : L.Sub Unit) (X : L.Sub κ) : rk ((Y.pow ι).tens X) = Nat.card ι * rk (Y.pow κ ⊓ X) := by
  rw [← rk_right]; congr 1; ext; simp only [mem_tens, mem_right, mem_inf, Lin.Sub.mem_pow, forall_and]; rw [forall_comm]

theorem exists_range_eq (r : R.Countable) : ∃ u : Site ↪ Site, R = (range u)ᶜ := by
  obtain ⟨e⟩ := Cardinal.eq.1 (Cardinal.mk_compl_of_infinite R (r.le_aleph0.trans_lt (Cardinal.aleph0_lt_mk))).symm
  exact ⟨e.toEmbedding.trans (.subtype _), by ext; simp [Function.Embedding.coe_trans]⟩

theorem via_fix (g : Perm Site) : ∀ s ∈ (range u)ᶜ, g.viaEmbedding u s = s := g.viaEmbedding_apply_of_notMem u

theorem on_hide {X : (Hide u F).Sub ι} : On S X ↔ On ((range u)ᶜ ∪ u '' S) (out X) := by
  refine ⟨fun ⟨U, l, c, f⟩ => ?_, fun o => ?_⟩
  · obtain ⟨V, v, o⟩ := exists_on (out X)
    obtain ⟨g, fix, d⟩ := exists_copy c ((v.preimage u.injective).mono sdiff_subset) (v.preimage u.injective) (disjoint_sdiff_right (s := U))
    have o' := On.image o (g.viaEmbedding u)
    rw [← out_perm, f g fix] at o'
    refine On.mono (On.inter o o') ?_
    rintro _ ⟨m, s, k, rfl⟩
    obtain ⟨s, rfl⟩ | n := em (s ∈ range u)
    · rw [g.viaEmbedding_apply] at m ⊢
      have : s ∈ U := by_contra fun n => d.notMem_of_mem_left m ⟨s, ⟨k, n⟩, rfl⟩
      exact .inr ⟨s, l this, by rw [fix s this]⟩
    · exact .inl (by rwa [via_fix g s n])
  · obtain ⟨V, l, v, f⟩ := o
    refine ⟨u ⁻¹' V, fun s m => by simpa using l m, v.preimage u.injective, fun g fix => out.eq_iff.1 (f _ fun s m => ?_)⟩
    obtain ⟨s, rfl⟩ | n := em (s ∈ range u)
    exacts [(g.viaEmbedding_apply u s).trans (congrArg u (fix s m)), via_fix g s n]

theorem far_disjoint (t : T.Countable) (s : S.Countable) (d : Disjoint (range u)ᶜ T) : ∀ᶠ g : Perm Site in far, Disjoint T (g.viaEmbedding u '' S) := by
  filter_upwards [eventually_disjoint ((t.union s).preimage u.injective)] with g k
  refine disjoint_image_right.2 (disjoint_left.2 fun s m n => ?_)
  obtain ⟨s, rfl⟩ | r := em (s ∈ range u)
  · exact k.notMem_of_mem_right ⟨s, .inr n, rfl⟩ (.inl (by simpa [g.viaEmbedding_apply] using m))
  · exact d.notMem_of_mem_left r (by simpa [via_fix g s r] using m)

namespace Members
variable {Y : J → (Hide u F).Sub Unit} (h : Members (range u)ᶜ T fun a => out (Y a))
include h

theorem far_off (X : (Hide u F).Sub ι) : ∀ᶠ g in far, On Tᶜ (out (perm g X)) :=
  let ⟨_, s, o⟩ := exists_on (out X); (far_disjoint h.spin s h.disjoint).mono fun _ => On.compl (On.image o _)

theorem indep_hide {X : (Hide u F).Sub ι} (o : On Tᶜ (out X)) (a) : Indep (Y a) X :=
  ⟨u ⁻¹' T, on_hide.2 (On.mono (h.lies a) (by rw [image_preimage_eq_inter_range]; grind)),
    on_hide.2 (On.mono o (by rw [← preimage_compl, image_preimage_eq_inter_range]; grind))⟩

omit h in
theorem far_eq {Y : (Hide u F).Sub Unit} {X : (Hide u F).Sub κ} {g} (i : Indep ((perm g Y).pow ι) X) :
    ∀ᶠ k in far, rk (((perm g Y).pow ι).tens X) = Nat.card ι * rk ((out Y).pow κ ⊓ out (perm k (perm g⁻¹ X))) := by
  simp only [rk_pow_tens]
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨x⟩⟩
  · simp
  have i : Indep (perm g Y) X := by
    convert Indep.of_apart (Class.comap (Apart X) (f := .pull fun _ => ()) i.apart); ext; simpa using ⟨fun h _ => h, (· x)⟩
  filter_upwards [eventually_conj (i.perm g⁻¹).symm] with k ⟨l, a, b⟩
  rw [perm_inv_perm] at b
  rw [← a, ← (perm g⁻¹).rk_eq, ← (perm l).rk_eq, ← out.rk_eq]; simp only [Hom.map_inf, Lax.map_pow, perm_inv_perm, b]

variable (Y) in
omit h in
def Among {ι : Type} [Finite ι] (A : (Hide u F).Sub ι) : Prop := On (range u) (out A) ∨ ∃ g a, (perm g (Y a)).pow ι = A

omit h in
theorem free_scalar {A : (Hide u F).Sub ι} (o : On (range u) (out A)) : Free A := fun κ _ X ⟨S, a, x⟩ => by
  have := rk_tens (On.indep (On.inter o (on_hide.1 a)) (on_hide.1 x) (by rw [disjoint_left]; aesop))
  rw [← out.rk_eq]; simpa [tens] using this

theorem isModule (p : (⊤ : SubField F).HasPackings) : IsModule (Imaginaries.Hide.scalar F u) (Among Y) := by
  refine ⟨⟨fun {_ _ A g} m _ => m.imp (fun o => ?_) fun ⟨k, a, e⟩ => ⟨g * k, a, by simp [← e, perm_mul]⟩, fun {ι _ A} m κ _ X S a x => ?_,
    fun {ι κ _ _ A B S} m n a b => ?_⟩, p, fun X => .inl ?_⟩
  · refine On.mono (On.image o _) ?_
    rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩; exact ⟨_, (g.viaEmbedding_apply u s).symm⟩
  · have i : Indep A X := ⟨S, by simpa using a, by simpa using x⟩
    clear a x
    rcases m with o | ⟨g, a, rfl⟩
    · exact (free_scalar o i).le
    obtain ⟨k, e, o⟩ := ((far_eq i).and (h.far_off (perm g⁻¹ X))).exists
    grw [e, h.thin_pow a o]; simp [mul_assoc]
  · have i : Indep A B := ⟨S, by simpa using a, by simpa using b⟩
    clear a b
    rcases m with o | ⟨g, a, rfl⟩
    · exact free_scalar o i
    rcases n with o | ⟨l, b, rfl⟩
    · rw [mul_comm, ← free_scalar o i.symm, ← rk_reindex (.prodComm ..)]; congr 1; ext; simp [and_comm]
    obtain ⟨k, e, d⟩ := ((far_eq i).and (far_disjoint h.spin ((h.spin.image (l.viaEmbedding u)).image (g⁻¹.viaEmbedding u)) h.disjoint)).exists
    have := h.rk_inf ((h.expr_member b).copy (g := k.viaEmbedding u * (g⁻¹.viaEmbedding u * l.viaEmbedding u))
      (fun s m => by simp [via_fix _ s m]) (by simpa [image_image] using d)) a
    simp only [perm_mul] at this
    simp [e, ← pow_inf, this]; ring
  · simpa using Imaginaries.acts_scalar.on (u := u) (on_univ X)

theorem exists_space [Complete F] (p : (⊤ : SubField F).HasPackings) : ∃ (L : Lin) (_ : Sited L) (_ : Complete L) (σ : SitedFieldEmbedding L (Hide u F)) (i : SitedFieldEmbedding F L)
    (y : J → L.Sub Unit), Scalars i ∧ (∀ a, Free (y a)) ∧ (∀ a, σ (y a) = Y a) ∧
      ∀ X, Submod T (fun a => out (Y a)) X ↔ On Tᶜ X ∧ ∃ Z, out (σ Z) = X := by
  have m := h.isModule p
  obtain ⟨L, _, _, σ, i, r, -, s, tight, inv, free, -⟩ := exists_submodules m
  have am (a) : Among Y (Y a) := .inr ⟨1, a, by simp⟩
  refine ⟨L, _, ‹_›, σ, i, fun a => r (Y a), s, fun a => free (am a), fun a => inv (tight_of_member m.1 (am a)), fun X => ⟨fun x => ⟨x.1, ?_⟩, ?_⟩⟩
  · obtain ⟨X, rfl⟩ : ∃ Z : (Hide u F).Sub Unit, out Z = X := ⟨(by unfold Hide; exact X), by with_unfolding_all rfl⟩
    refine ⟨r X, congrArg _ (inv fun ι _ A a i => ?_)⟩
    rcases a with o | ⟨g, a, rfl⟩
    · exact free_scalar o i
    have t : Tendsto (· * g⁻¹) far far := tendsto_iInf.2 fun S => tendsto_principal.2 <| (eventually_disjoint (S.2.union (S.2.image ⇑g⁻¹))).mono
      fun k d => d.mono subset_union_left (by rw [Perm.coe_mul, image_comp]; exact image_mono subset_union_right)
    obtain ⟨k, e, e'⟩ := ((far_eq i).and (t.eventually (far_eq (ι := Unit) (g := 1) (Y := Y a) (X := X) (by simpa using h.indep_hide x.1 a)))).exists
    simp only [inv_one, perm_one, perm_mul, Nat.card_unique, Nat.cast_one, one_mul] at e'
    rw [e, ← e', rk_pow_tens, ← out.rk_eq]; simp [h.rk_inf x a, mul_assoc]
  · rintro ⟨o, Z, rfl⟩
    refine ⟨o, fun a => ?_⟩
    have := tight Z (am a) (h.indep_hide o a)
    rw [← Lin.Sub.pow_unit (Q := Y a), rk_pow_tens] at this
    simpa [← Hom.map_inf] using this.ge

end Members

theorem theta_eq {L L' N : Lin} [Sited L] [Sited L'] [Sited N] [Complete L] [Complete L'] (σ : SitedFieldEmbedding L N) (τ : SitedFieldEmbedding L' N) {a b a' b'}
    (ha : Free a) (hb : Free b) (ha' : Free a') (hb' : Free b') (ea : τ a' = σ a) (eb : τ b' = σ b) :
    ((stone L).map (theta a b) (isLevelFunctionOf_theta_specFlag ha hb).1).image σ.toEmb = ((stone L').map (theta a' b') (isLevelFunctionOf_theta_specFlag ha' hb').1).image τ.toEmb := by
  let k := τ.range.preimage σ
  obtain ⟨i, e⟩ := exists_fEmb_lift τ (σ.comp (incl k)) fun _ _ X => let ⟨Y, _, e⟩ := k.toClass.incl_mem X; ⟨Y, e⟩
  have e (X : (space k).Sub Unit) : τ (i X) = σ (incl k X) := congr($e X)
  obtain ⟨a, rfl⟩ : ∃ x, incl k x = a := ⟨Class.toLin _ a ⟨a', trivial, ea⟩, Class.incl_toLin ..⟩
  obtain ⟨b, rfl⟩ : ∃ x, incl k x = b := ⟨Class.toLin _ b ⟨b', trivial, eb⟩, Class.incl_toLin ..⟩
  obtain rfl := τ.eq_iff.1 (ea.trans (e a).symm); obtain rfl := τ.eq_iff.1 (eb.trans (e b).symm)
  have fa := free_of_fEmb _ ha; have fb := free_of_fEmb _ hb
  rw [← image_theta fa fb _ ha hb, ← image_theta fa fb _ ha' hb']
  exact Label.ext fun V _ => (e _).symm

theorem theta_mem {L : Lin} [Sited L] [Complete L] (k : SubField L) {a b} (ha : Free a) (hb : Free b) (ma : k a) (mb : k b) :
    ((stone L).map (theta a b) (isLevelFunctionOf_theta_specFlag ha hb).1).In k.toClass := by
  obtain ⟨a, rfl⟩ : ∃ x, incl k x = a := ⟨Class.toLin _ a ma, Class.incl_toLin ..⟩
  obtain ⟨b, rfl⟩ : ∃ x, incl k x = b := ⟨Class.toLin _ b mb, Class.incl_toLin ..⟩
  rw [← image_theta (free_of_fEmb _ ha) (free_of_fEmb _ hb) _ ha hb]
  exact fun _ => Class.incl_mem ..

end FiniteCoverTheory.ApproximateModules
