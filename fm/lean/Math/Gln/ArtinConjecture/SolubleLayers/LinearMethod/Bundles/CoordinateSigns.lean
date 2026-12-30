import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SufficientSets.SelmerBundles
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Reduction.Lines
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles.BundleAsymmetry
open R R.Setting R.Moduli R.Red Matrix Lines Filter Function
variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {X : SliceRing p D.d} {y : D.Pt X} {x : D.W} {𝓕 : Filter D.Probe}
  {A κ : Type} [CommRing A] [CA.IsCNL A] [Field κ] [Algebra A κ] [CharP κ p] {Q Q' : Finset D.Probe} {L B : D.Layer} {ρ : MatRep D.GK (ZMod p) κ}

variable (A y ρ) in
structure Ctx : Prop where
  inU : D.MemOpenSet y
  near : D.Near y ρ
  rep : ρ.IsRep A (pPlaces p)
  row : RowFixed ρ
  lined : ∀ {B : D.Layer} {Q}, B.Sufficient y Q → (up B ρ).Lined A D.E (pPlaces p) D.E.ConjugatePlaces (marksL B Q) (layerRows B Q ρ)
  pt : ∀ {B : D.Layer} {Q}, B.Sufficient y Q → (up B ρ).IsBundlePoint A (pPlaces p) (marksL B Q) (layerRows B Q ρ)

variable (B Q) in
abbrev lev := pPlaces p ∪ primes B.U.toSubgroup (marksL B Q)
variable (A B Q ρ) in
abbrev LevelCocycles₂ := (up B ρ).cocycles A (lev Q B)
def el (b : Bool) (q : D.Probe) (g : D.GK) : D.GK := g * cond b q.φK q.τK * g⁻¹
variable (B ρ) in
def co (b : Bool) (q : D.Probe) (g : D.GK) : (B.U.toSubgroup → ZMod p → κ) →ₗ[κ] κ :=
  LinearMap.proj 0 ∘ₗ (ρ g⁻¹).mulVecLin ∘ₗ LinearMap.proj (inK B.U.toSubgroup (el b q g))

theorem el_mem_toSubgroup {q : D.Probe} (h : q.φ ∈ B.U) (b g) : (el b q g : 𝔾 p) ∈ B.U.toSubgroup :=
  B.conj_mem _ (D.setting_le_conjugationFixedField g.2) _ (by cases b; exacts [q.τ_mem B, h])
theorem co_eq {q : D.Probe} (m : q.φ ∈ B.U) (b g h) : co B ρ b q g h = (ρ g⁻¹ *ᵥ h ⟨_, el_mem_toSubgroup m b g⟩) 0 := by rw [← inK_of_mem]; rfl
theorem co_mono (h : Q ⊆ Q') : LevelCocycles₂ A Q B ρ ≤ LevelCocycles₂ A Q' B ρ := MatRep.cocycles_mono (Set.union_subset_union_right _
  (Set.iUnion_mono' fun z => ⟨(⟨z.1, h z.1.2⟩, z.2), subset_rfl⟩))

variable (B) in
def rs (h : (⊤ : D.Layer).U.toSubgroup → ZMod p → κ) (x : B.U.toSubgroup) := h ⟨x, (le_top : B ≤ ⊤) x.2⟩
theorem coord_restrict₂ {q : D.Probe} (m : q.φ ∈ B.U) (b g h) : co B ρ b q g (rs B h) = co ⊤ ρ b q g h := by
  rw [co_eq m, co_eq ((le_top : B ≤ ⊤) m)]; rfl

theorem lev_le {M : Subgroup (𝔾 p)} {S} (h : IsLevel M S) (le : B.U.toSubgroup ≤ M) (k : ∀ z, (marksL B Q z).w ∈ S) : lev Q B ⊆ S :=
  Set.union_subset h.pPlaces_subset (Set.iUnion_subset fun z => by rintro _ ⟨g, hg, rfl⟩; exact h.toIsPrimeSet.1 g (le hg) _ (k z))

theorem restrict_mem_levelCocycles {h} (m : h ∈ LevelCocycles₂ A Q ⊤ ρ) : rs B h ∈ LevelCocycles₂ A Q B ρ := by
  refine MatRep.cocycles_mono (Set.union_subset_union_right _ (Set.iUnion_subset fun z => ?_)) (res_mem (up ⊤ ρ) (galoisExt (le_top : B ≤ ⊤)).le m)
  rintro _ ⟨g, hg, rfl⟩
  let a : D.GK := ⟨g, (⊤ : D.Layer).le_K hg⟩ * (⊤ : D.Layer).lift z.2
  exact Set.mem_iUnion.2 ⟨(z.1, B.toGal a), (a * (B.lift (B.toGal a))⁻¹ : D.GK), B.toGal_eq_one.1 (by simp), by simp [Layer.marked, a, mul_smul]⟩

theorem ev_notMem (F : D.Generic X x 𝓕) (Q : Finset D.Probe) : ∀ᶠ q in 𝓕, q ∉ Q :=
  (F.notMem ((D.isPrimeSet_primesUnderProbes Q).mono D.setting_le_conjugationFixedField)).mono fun q h m => h ⟨q, m, Place.mem_prime_self _ _⟩

variable (A Q B ρ) in
def Pres (δ : Bool → Q → (⊤ : D.Layer).Gal → ℤˣ) : Prop := ∀ h ∈ LevelCocycles₂ A Q ⊤ ρ, ∃ h' ∈ LevelCocycles₂ A Q B ρ, ∀ b (q : Q) g,
  co B ρ b q (B.lift g) h' = (δ b q (Layer.res le_top g) : ℤ) * co ⊤ ρ b q (Layer.lift ⊤ (Layer.res le_top g)) h

namespace Ctx
variable (H : Ctx y A ρ)
include H

theorem fix (b q g v) : (ρ g⁻¹ *ᵥ ρ (el b q g) *ᵥ v) 0 = (ρ g⁻¹ *ᵥ v) 0 := by
  rw [mulVec_rep, el, mul_assoc, inv_mul_cancel_left, ← mulVec_rep]
  cases b
  · simp only [cond_false, H.rep.unr q.τK ⟨_, q.notMem_pPlaces, q.isDeep.isTau.1.1⟩, one_mulVec]
  · exact H.row.mulVec {q} q (by simp) _

theorem co_congr {q : D.Probe} (m : q.φ ∈ B.U) {h} (hh : h ∈ LevelCocycles₂ A Q B ρ) (b) {g g'} (e : B.toGal g = B.toGal g') : co B ρ b q g h = co B ρ b q g' h := by
  let u : B.U.toSubgroup := ⟨(g * g'⁻¹ : D.GK), B.toGal_eq_one.1 (by simp [e])⟩
  have : h ⟨_, el_mem_toSubgroup m b g⟩ + ρ (el b q g) *ᵥ h u = h u + ρ (g * g'⁻¹) *ᵥ h ⟨_, el_mem_toSubgroup m b g'⟩ :=
    (hh.mul ⟨_, el_mem_toSubgroup m b g⟩ u).symm.trans ((congrArg h (Subtype.ext (by cases b <;> simp [u, el, mul_assoc]))).trans (hh.mul u ⟨_, el_mem_toSubgroup m b g'⟩))
  have := congrArg (fun v => (ρ g⁻¹ *ᵥ v) 0) this
  simp only [mulVec_add, Pi.add_apply, H.fix] at this
  rw [mulVec_rep, inv_mul_cancel_left] at this
  rw [co_eq m, co_eq m]; linear_combination this

theorem lower (s : B.Sufficient y Q') (le : Q ⊆ Q') {h} (hh : h ∈ LevelCocycles₂ A Q' B ρ) : h ∈ LevelCocycles₂ A Q B ρ ↔ ∀ q ∈ Q', q ∉ Q → ∀ g, co B ρ false q (B.lift g) h = 0 := by
  have l := H.lined s
  have n (z : B.Places Q') (m : z.1.1 ∉ Q) : (marksL B Q' z).w ∉ lev Q B := not_or_intro (l.new.not_mem z) fun k => by
    obtain ⟨w, g, a, b⟩ := Set.mem_iUnion.1 k
    exact m (l.new.inj (⟨w.1, le w.1.2⟩, w.2) z g a b ▸ w.1.2)
  refine ⟨fun k q a b g => (congrArg (ρ (B.lift g)⁻¹ 0 ⬝ᵥ ·) (k.unr _ (Bundle.τ_mem (l.new.deep (⟨q, a⟩, g)) (n _ b)))).trans (dotProduct_zero _), fun k => ?_⟩
  have l' : (up B ρ).Lined A D.E (lev Q B) D.E.ConjugatePlaces (fun z : {z : B.Places Q' // z.1.1 ∉ Q} => marksL B Q' z) (layerRows B Q' ρ ·.1) :=
    ⟨l.odd, ⟨l.bal.le, Bundle.level l.bal.level _, l.bal.stable, subset_rfl, fun _ h => ⟨.inl h.1, h.2⟩⟩, l.rep.mono Set.subset_union_left,
      ⟨(l.new.deep ·.1), fun z => n z z.2, fun i j g a b => Subtype.ext (l.new.inj i j g a b)⟩, (l.line ·.1)⟩
  refine Bundle.mem_cocycles_of_s l' (MatRep.cocycles_mono (Set.union_subset (fun _ h => .inl (.inl h)) (Set.iUnion_subset fun z w hw => ?_)) hh)
    fun z => k _ z.1.1.2 z.2 z.1.2
  by_cases m : z.1.1 ∈ Q
  exacts [.inl (.inr (Set.mem_iUnion.2 ⟨(⟨_, m⟩, z.2), hw⟩)), .inr (Set.mem_iUnion.2 ⟨⟨z, m⟩, hw⟩)]

theorem exists_s (s : B.Sufficient y Q) {q} (m : q ∈ Q) (s' : B.Sufficient y (Q.erase q)) : ∃ h ∈ LevelCocycles₂ A Q B ρ, ∀ g, co B ρ false q (B.lift g) h ≠ 0 := by
  obtain ⟨c, hc⟩ : ∃ c, ∀ {Q}, B.Sufficient y Q → FiniteDimensional κ (LevelCocycles₂ A Q B ρ) ∧ Module.finrank κ (LevelCocycles₂ A Q B ρ) = Q.card * Fintype.card B.Gal + c := by
    refine ⟨B.U.toSubgroup.relIndex D.E.E * Fintype.card (ZMod p) + Module.finrank κ (LinearMap.range (cobd (up B ρ).lin)), fun {Q} s => ?_⟩
    rw [show LevelCocycles₂ A Q B ρ = (up B ρ).selmerCocyclesTrivialOn A (lev Q B) ∅ from left_eq_inf.2 fun _ _ _ => False.elim, ← Bundle.finrank_selmer_add_finrank_coboundaries (H.lined s),
      Bundle.finrank_Y (H.lined s) (H.pt s)]
    exact ⟨Bundle.finiteDimensional_selmerCocycles (H.lined s) _, by simp [add_assoc]⟩
  obtain ⟨_, a⟩ := hc s
  obtain ⟨_, b⟩ := hc s'
  let f := LinearMap.pi fun g => co B ρ false q (B.lift g)
  have le := Submodule.finrank_mono (s := LevelCocycles₂ A Q B ρ ⊓ LinearMap.ker f) (t := LevelCocycles₂ A (Q.erase q) B ρ) fun h k =>
    (H.lower s (Q.erase_subset q) k.1).2 fun r a b => Finset.eq_of_mem_of_notMem_erase a b ▸ congrFun k.2
  have rn := Bundle.rank_nullity (LevelCocycles₂ A Q B ρ) f
  rw [← Finset.card_erase_add_one m] at a
  obtain ⟨h, a, b⟩ := (Submodule.eq_top_of_finrank_eq (((LevelCocycles₂ A Q B ρ).map f).finrank_le.antisymm (by rw [Module.finrank_pi]; linarith))).ge (x := 1) trivial
  exact ⟨h, a, fun g => (congrFun b g).trans_ne one_ne_zero⟩

theorem detect (F : D.Generic X x 𝓕) (a : D.GK) {h} (hh : h ∈ LevelCocycles₂ A Q B ρ) (n : h ∉ LinearMap.range (cobd (up B ρ).lin)) :
    ∀ᶠ q in 𝓕, ∃ g, (⊤ : D.Layer).toGal g = (⊤ : D.Layer).toGal a ∧ co B ρ true q g h ≠ 0 := by
  contrapose! n
  obtain ⟨U, _, le, ev⟩ : ∃ U : Filter D.Probe, U.NeBot ∧ U ≤ 𝓕 ∧ ∀ᶠ q in U, ∀ g, (⊤ : D.Layer).toGal g = (⊤ : D.Layer).toGal a → co B ρ true q g h = 0 :=
    ⟨_, frequently_iff_neBot.1 n, inf_le_left, le_principal_iff.1 inf_le_right⟩
  let V : Submodule κ (B.U.toSubgroup → ZMod p → κ) := ⟨⟨⟨{h | ∀ᶠ q in U, ∀ g, (⊤ : D.Layer).toGal g = (⊤ : D.Layer).toGal a → co B ρ true q g h = 0},
    fun a b => (Eventually.and a b).mono fun _ h g e => by rw [map_add, h.1 g e, h.2 g e, add_zero]⟩, by simp⟩,
    fun _ _ a => Eventually.mono a fun _ h g e => by rw [map_smul, h g e, smul_zero]⟩
  obtain ⟨S, hS, hu⟩ := LimitField.exists_level B.U
  have l := Bundle.level (K := D.K) (hS.mono le_top) (marksL B Q)
  have l' := (l.mono (show (⊤ : D.Layer).U.toSubgroup ≤ D.K from D.Kω_le_K)).toIsPrimeSet
  have sp := ((F.split B).filter_mono le).mono fun q => (q.split_iff B).1
  have hle : B ≤ ⊤ := le_top
  refine descent (A := A) (S := S ∪ primes D.K (marksL B Q)) (up ⊤ ρ) (galoisExt hle) (cobd_injective fun v => H.near.eq_zero_of_fixed H.inU B.U)
    (H.rep.res _).cont B.U.isOpen (fun w hw => inf_le_left.trans (hu w (hw ∘ .inl))) (fun g hg => (Layer.isGalPExt hle).pow_mem.imp fun _ h => h g hg)
    (_ ⊓ V) inf_le_left (fun b k hk => ⟨act_mem _ _ l'.1 hk.1 b, (sp.and hk.2).mono fun q h g e => ?_⟩) (fun v hv k => ?_)
    ⟨MatRep.cocycles_mono (lev_le l B.le_K fun z => .inr (Set.mem_iUnion.2 ⟨z, Place.mem_prime_self _ _⟩)) hh, ev⟩
  · let c : D.GK := ⟨b, D.Kω_le_K b.2⟩
    rw [← h.2 (c⁻¹ * g) (by rw [map_mul, map_inv, ((⊤ : D.Layer).toGal_eq_one (g := c)).2 b.2, inv_one, one_mul, e]), co_eq h.1, co_eq h.1,
      _root_.mul_inv_rev, inv_inv, ← mulVec_rep]
    exact congrArg (fun x => (ρ g⁻¹ *ᵥ ρ c *ᵥ k x) 0) (Subtype.ext (by simp [el, c, mul_assoc]))
  have G : IsGaloisExt D.K.toSubgroup (⊤ : D.Layer).U.toSubgroup := ⟨D.Kω_le_K, fun g hg => (⊤ : D.Layer).conj_mem g (D.setting_le_conjugationFixedField hg)⟩
  obtain ⟨u, e⟩ : Moduli.act ρ G a⁻¹ v ∈ LinearMap.range (cobd (ρ.res G.le).lin) := by_contra fun n => by
    obtain ⟨q, ⟨m, z⟩, n⟩ := ((sp.and k.2).and ((F.detect H.inU H.near G.le le_rfl l' (act_mem ρ G l.toIsPrimeSet.1 hv a⁻¹) n).filter_mono le)).exists
    refine n (hle m) (Eq.trans ?_ (z a rfl))
    rw [co_eq m]; exact congrArg (fun x => (ρ a⁻¹ *ᵥ v x) 0) (Subtype.ext (by simp [el]))
  rw [← (Moduli.act ρ G).self_inv_apply a v, ← e]
  refine ⟨ρ a *ᵥ u, funext fun x => ?_⟩
  change ρ ⟨x, G.le x.2⟩ *ᵥ ρ a *ᵥ u - ρ a *ᵥ u = ρ a *ᵥ (ρ (a⁻¹ * ⟨x, G.le x.2⟩ * a) *ᵥ u - u)
  simp only [mulVec_sub, mulVec_rep, mul_assoc, mul_inv_cancel_left]

theorem co_cobd {q : D.Probe} (m : q.φ ∈ B.U) {h} (k : h ∈ LinearMap.range (cobd (up B ρ).lin)) (b g) : co B ρ b q g h = 0 := by
  obtain ⟨v, rfl⟩ := k
  rw [co_eq m]; exact (dotProduct_sub _ _ _).trans (sub_eq_zero.2 (H.fix b q g v))

theorem detect_vec (F : D.Generic X x 𝓕) (s : B.Sufficient y Q) (a) (u : Bool → Q → B.Gal → κ) : ∀ᶠ q in 𝓕, ∀ h ∈ LevelCocycles₂ A Q B ρ,
    (∀ b (r : Q) g, co B ρ b r (B.lift g) h = u b r g) → (∀ g, Layer.res le_top g = a → co B ρ true q (B.lift g) h = 0) → ∀ b r g, u b r g = 0 := by
  obtain n | ⟨k, hk, e⟩ := em' (∃ h ∈ LevelCocycles₂ A Q B ρ, ∀ b (r : Q) g, co B ρ b r (B.lift g) h = u b r g)
  · exact .of_forall fun _ h a b => (n ⟨h, a, b⟩).elim
  by_cases c : k ∈ LinearMap.range (cobd (up B ρ).lin)
  · exact .of_forall fun _ _ _ _ _ b r g => (e b r g).symm.trans (H.co_cobd (Moduli.φ_mem s.splits _ r.2) c _ _)
  filter_upwards [H.detect F (Layer.lift ⊤ a) hk c, F.split B] with q ⟨g, hg, n⟩ m h hh e' z
  rw [q.split_iff] at m
  have d (b) (w : B.Places Q) : co B ρ b w.1 (B.lift w.2) (k - h) = 0 := by rw [map_sub, e, e', sub_self]
  have := H.co_cobd m (Bundle.point_inj (H.lined s) (H.pt s).detects (sub_mem hk hh) (funext (Sum.rec (d false) (d true)))) true g
  rw [map_sub, ← H.co_congr m hh true (B.toGal_lift _), z _ (hg.trans (Layer.toGal_lift _ _)), sub_zero] at this
  exact (n this).elim

theorem step (F : D.Generic X x 𝓕) (s : B.Sufficient y Q) {h} (hh : h ∈ LevelCocycles₂ A Q ⊤ ρ) : ∀ᶠ q in 𝓕, B.Sufficient y (insert q Q) → ∀ δ, Pres A (insert q Q) B ρ δ →
    ∀ b (r : Q) a a', co ⊤ ρ b r (Layer.lift ⊤ a) h ≠ 0 → δ b ⟨r, Finset.mem_insert_of_mem r.2⟩ a = δ true ⟨q, Q.mem_insert_self q⟩ a' := by
  filter_upwards [eventually_all.2 fun a => eventually_all.2 fun ε : ℤˣ => eventually_all.2 fun δ : Bool → Q → (⊤ : D.Layer).Gal → ℤˣ =>
    H.detect_vec F s a fun b r g => (((δ b r (Layer.res le_top g) : ℤ) : κ) - (ε : ℤ)) * co ⊤ ρ b r (Layer.lift ⊤ (Layer.res le_top g)) h]
    with q key s' δ pr b r a a' n
  have le := Q.subset_insert q
  obtain ⟨k, hk, e⟩ := pr h (co_mono le hh)
  have low := (H.lower s' le hk).2 fun r m n g => by rw [e _ ⟨r, m⟩, (H.lower (s'.of_le le_top) le (co_mono le hh)).1 hh r m n, mul_zero]
  have d (c : κ) (b) (r : ↥(insert q Q)) (g) : co B ρ b r (B.lift g) (k - c • rs B h) =
      ((δ b r (Layer.res le_top g) : ℤ) - c) * co ⊤ ρ b r (Layer.lift ⊤ (Layer.res le_top g)) h := by
    have m := Moduli.φ_mem s'.splits _ r.2
    rw [map_sub, map_smul, e, coord_restrict₂ m, sub_mul, H.co_congr ((le_top : B ≤ ⊤) m) hh b (g := B.lift g)
      ((congrArg (Layer.res le_top) (B.toGal_lift g)).trans (Layer.toGal_lift _ _).symm)]; rfl
  obtain ⟨g, rfl⟩ := Layer.res_surjective (le_top : B ≤ ⊤) a
  have := key a' (δ true ⟨q, Q.mem_insert_self q⟩ a') (fun b r => δ b ⟨r, le r.2⟩) _ (sub_mem low (Submodule.smul_mem _ _ (restrict_mem_levelCocycles hh)))
    (fun b r => d _ b ⟨r, le r.2⟩) (fun g e => by rw [d _ _ ⟨q, Q.mem_insert_self q⟩, e, sub_self, zero_mul]) b r g
  have inj (u v : ℤˣ) : ((u : ℤ) : κ) = (v : ℤ) → u = v := by
    have := Ring.neg_one_ne_one_of_char_ne_two ((ringChar.eq κ p).trans_ne D.p_ne_two)
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;> simp [this, this.symm]
  exact inj _ _ (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right n))

theorem exists_spare (s : B.Sufficient y Q) (le : L ≤ B) (hs : L.Splits Q) (n) :
    ∃ Q', Q ⊆ Q' ∧ Q.card + n ≤ Q'.card ∧ L.Splits Q' ∧ B.Sufficient y Q' ∧ ∀ q, B.Sufficient y (Q'.erase q) := by
  obtain ⟨x, 𝓕, F, sim⟩ := H.inU.exists_generic
  induction n generalizing Q with (have ev := sim.and ((ev_notMem F Q).and (eventually_insert F hs)))
  | succ n ih =>
    obtain ⟨q, a, b, c⟩ := F.exists ev
    obtain ⟨Q', i, j, k⟩ := ih (s.mono (Q.subset_insert q) (c.mono le) ((Finset.forall_mem_insert ..).2 ⟨a, s.simple⟩)) c
    exact ⟨Q', (Q.subset_insert q).trans i, by rw [Finset.card_insert_of_notMem b] at j; omega, k⟩
  | zero =>
    obtain ⟨T, -, a, t⟩ := F.exists_sufficient H.inU ev (fun _ => (·.1)) (L := L) (Q₀ := ∅) ⟨by simp, by simp⟩ (by simp)
    have u : L.Splits (Q ∪ T) := ⟨by
      simp only [Finset.forall_mem_union]
      exact ⟨fun q h => ⟨hs.distinct q h, fun r k => (a r k).2.2.distinct q (by simp [h]) r (by simp)⟩,
        fun q h => ⟨fun r k => (a q h).2.2.distinct q (by simp) r (by simp [k]), t.splits.distinct q h⟩⟩, Finset.forall_mem_union.2 ⟨hs.split, t.splits.split⟩⟩
    have key {V W} (v : B.Sufficient y V) (i : V ⊆ W) (j : W ⊆ Q ∪ T) := v.mono i ((u.mono le).subset j) fun q h => Finset.forall_mem_union.2 ⟨s.simple, t.simple⟩ q (j h)
    refine ⟨_, Finset.subset_union_left, Finset.card_mono Finset.subset_union_left, u, key s (by simp) subset_rfl, fun q => ?_⟩
    by_cases m : q ∈ T
    exacts [key s (by simp [Finset.subset_erase, a q m]) (Finset.erase_subset _ _), key (t.of_le le) (by simp [Finset.subset_erase, m]) (Finset.erase_subset _ _)]

theorem main (s : B.Sufficient y Q) (le : L ≤ B) (hs : L.Splits Q) (n) : ∃ Q', Q ⊆ Q' ∧ n ≤ Q'.card ∧ L.Splits Q' ∧ B.Sufficient y Q' ∧
    ∀ δ, Pres A Q' B ρ δ → ∃ ε, (∀ q, ∃ b, ∀ a, δ b q a = ε) ∧ ∃ q, (∀ a, δ false q a = ε) ∧ ∃ a, δ true q a = ε := by
  obtain ⟨x, 𝓕, F, sim⟩ := H.inU.exists_generic
  obtain ⟨T, sub, c, hs, s, sp⟩ := H.exists_spare s le hs n
  have t := s.of_le le_top
  choose h hh nz using fun r : T => H.exists_s t r.2 ((sp r).of_le le_top)
  obtain ⟨k, hk, r, a, nk⟩ : ∃ h ∈ LevelCocycles₂ A T ⊤ ρ, ∃ (r : T) (a : _), co ⊤ ρ true r (Layer.lift ⊤ a) h ≠ 0 := by
    by_contra! z
    have := LinearMap.finrank_le_finrank_of_injective (f := (LinearMap.funLeft κ κ Sum.inl).domRestrict ((up ⊤ ρ).lineSpace A (pPlaces p) ∅ (marksL ⊤ T) (layerRows ⊤ T ρ))) (by
      rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩ e
      exact Subtype.ext (funext (Sum.rec (congrFun e) fun w => (z a ha.1 w.1 w.2).trans (z b hb.1 w.1 w.2).symm)))
    rw [Bundle.point_Y (H.lined t) (H.pt t), Module.finrank_pi] at this
    have _ : (⊤ : D.Layer).U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    exact this.not_gt (lt_add_of_pos_right _ (Nat.mul_pos (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero) Fintype.card_pos))
  obtain ⟨q, ⟨si, u⟩, e, f⟩ := F.exists ((sim.and (eventually_insert F hs)).and ((eventually_all.2 fun r => H.step F s (hh r)).and (H.step F s hk)))
  have i := T.subset_insert q
  have s' := s.mono i (u.mono le) ((Finset.forall_mem_insert ..).2 ⟨si, s.simple⟩)
  refine ⟨_, sub.trans i, le_trans (by omega) (Finset.card_mono i), u, s', fun δ pr => ?_⟩
  replace e (r a a') := e r s' δ pr false r a a' (nz r a)
  refine ⟨_, fun ⟨w, m⟩ => ?_, ⟨r, i r.2⟩, (e r · 1), a, f s' δ pr true r a 1 nk⟩
  obtain rfl | m := Finset.mem_insert.1 m
  exacts [⟨true, fun a => (e r 1 a).symm.trans (e r 1 1)⟩, ⟨false, (e ⟨w, m⟩ · 1)⟩]
end Ctx
end ArtinSoluble.L.LagrangianBundles.BundleAsymmetry
