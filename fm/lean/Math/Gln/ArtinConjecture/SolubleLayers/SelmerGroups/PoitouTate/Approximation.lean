import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.Defs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.Basic
noncomputable section
namespace ArtinSoluble.PoitouTate₃
open Filter
variable {p : ℕ}

theorem los {ι α : Type} [Nonempty α] {F : Filter ι} {P : ι → α → Prop} (h : ∀ s : ι → α, ∀ᶠ m in F, P m (s m)) :
    ∀ᶠ m in F, ∀ x, P m x :=
  (h fun m => Classical.epsilon fun x => ¬ P m x).mono fun m h x => by_contra fun hx =>
    Classical.epsilon_spec (p := fun x => ¬ P m x) ⟨x, hx⟩ h

abbrev LimitOpenNormalSubgroup (p : ℕ) := OpenNormalSubgroup (𝔾 p)

theorem mk_le {G : Type} [Group G] {N N' : Subgroup G} (h : N ≤ N') {a b : G} (e : (a : G ⧸ N) = b) : (a : G ⧸ N') = b :=
  QuotientGroup.eq.2 (h (QuotientGroup.eq.1 e))

theorem mem_of_mk {G : Type} [Group G] {N K : Subgroup G} (h : N ≤ K) {a b : G} (e : (a : G ⧸ N) = b) : a ∈ K ↔ b ∈ K := by
  rw [← K.mul_mem_cancel_right (h (QuotientGroup.eq.1 e)), mul_inv_cancel_left]

theorem ev_le (K : LimitField p) : ∀ᶠ N : LimitOpenNormalSubgroup p in atBot, N.toSubgroup ≤ K := by
  obtain ⟨N, h⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one K.isOpen K.one_mem
  exact (eventually_le_atBot N).mono fun _ l _ hx => h (l hx)

theorem quoSeq_spec (N : LimitOpenNormalSubgroup p) : (∀ m, IsOpen ((quoSeq N m).ker : Set GQ)) ∧
    ∀ s : ℕ → GQ, ∀ᶠ m in NatHyperfilter, quoSeq N m (s m) = (ofSeq p s : 𝔾 p ⧸ N.toSubgroup) := by
  classical
  refine Classical.epsilon_spec (p := fun q : ℕ → GQ →* 𝔾 p ⧸ N.toSubgroup => (∀ m, IsOpen ((q m).ker : Set GQ)) ∧
    ∀ s : ℕ → GQ, ∀ᶠ m in NatHyperfilter, q m (s m) = (ofSeq p s : 𝔾 p ⧸ N.toSubgroup)) ?_
  obtain ⟨M, hM⟩ := GaloisSeq.exists_field_subset N.toOpenSubgroup.mem_nhds_one
  choose r hr using fun a : 𝔾 p ⧸ M.field.toSubgroup => M.field.exists_ofSeq a.out
  have key : ∀ s t, (ofSeq p s : 𝔾 p ⧸ M.field.toSubgroup) = ofSeq p t ↔ ∀ᶠ m in NatHyperfilter, (s m : GQ ⧸ M.U m) = t m := fun s t => by
    simp only [QuotientGroup.eq, ← map_inv, ← map_mul]; exact M.ofSeq_mem_field _
  let f : ℕ → GQ → 𝔾 p ⧸ N.toSubgroup := fun m x => ofSeq p (r (Function.invFun (fun a => (r a m : GQ ⧸ M.U m)) x))
  have hf : ∀ s : ℕ → GQ, ∀ᶠ m in NatHyperfilter, f m (s m) = ofSeq p s := fun s => by
    have h1 : ∀ a, ∀ᶠ m in NatHyperfilter, (r a m : GQ ⧸ M.U m) = s m → (ofSeq p (r a) : 𝔾 p ⧸ N.toSubgroup) = ofSeq p s :=
      fun a => Ultrafilter.eventually_imp.2 fun h => .of_forall fun _ => mk_le (N := M.field.toSubgroup) hM ((key _ _).2 h)
    filter_upwards [eventually_all.2 h1, (key (r (ofSeq p s)) s).1 ((QuotientGroup.eq.2 (hr _)).symm.trans (Quotient.out_eq _))]
      with m h1 h2
    exact h1 _ (Function.invFun_eq (f := fun a => (r a m : GQ ⧸ M.U m)) ⟨_, h2⟩)
  have hm : ∀ᶠ m in NatHyperfilter, ∀ x y, f m (x * y) = f m x * f m y := los fun s => los fun t => by
    filter_upwards [hf s, hf t, hf (s * t)] with m a b c
    rw [a, b, ← QuotientGroup.mk_mul, ← map_mul]; exact c
  refine ⟨fun m => if h : ∀ x y, f m (x * y) = f m x * f m y then .mk' _ h else 1, fun m => ?_, fun s => ?_⟩
  · refine Subgroup.isOpen_mono (fun x hx => ?_) (M.isOpen m)
    dsimp only
    split_ifs with h
    · refine Eq.trans ?_ (MonoidHom.mk' _ h).map_one
      simp only [MonoidHom.mk'_apply, f, (QuotientGroup.eq_one_iff x).2 hx, QuotientGroup.mk_one]
    · rfl
  · filter_upwards [hm, hf s] with m a b
    rw [dif_pos a]; exact b

theorem placeSeq_spec (N : LimitOpenNormalSubgroup p) (w : Place p) : ∃ n ∈ N, w = n • Place.ofSeq p (placeSeq N w) := by
  refine Classical.epsilon_spec (p := fun v => ∃ n ∈ N, w = n • Place.ofSeq p v) ?_
  obtain ⟨g, v, rfl⟩ := w.exists_eq_smul_ofSeq
  obtain ⟨s, hs⟩ := LimitField.exists_ofSeq N.toOpenSubgroup g⁻¹
  exact ⟨fun m => s⁻¹ m • v m, _, hs, by rw [← Place.ofSeq_smul, smul_smul, map_inv]; simp⟩

def sec (i : Idx p) (x : GQ) : 𝔾 p := (quoSeq i.1 i.2 x).out
def fld (K : Subgroup (𝔾 p)) (i : Idx p) : Subgroup GQ := (K.map (QuotientGroup.mk' i.1.toSubgroup)).comap (quoSeq i.1 i.2)
def pl (w : Place p) (i : Idx p) : QPlace := placeSeq i.1 w i.2

theorem mk_sec (i : Idx p) (x : GQ) : (sec i x : 𝔾 p ⧸ i.1.toSubgroup) = quoSeq i.1 i.2 x := Quotient.out_eq _

theorem isOpen_fld (K : Subgroup (𝔾 p)) (i : Idx p) : IsOpen (fld K i : Set GQ) :=
  Subgroup.isOpen_mono (Subgroup.ker_le_comap _ _) ((quoSeq_spec i.1).1 i.2)
theorem fld_mono {K L : Subgroup (𝔾 p)} (h : K ≤ L) (i : Idx p) : fld K i ≤ fld L i :=
  Subgroup.comap_mono (Subgroup.map_mono h)
theorem fld_top (i : Idx p) : fld ⊤ i = ⊤ := eq_top_iff.2 fun x _ => ⟨sec i x, trivial, mk_sec i x⟩
def approxOpenNormalSubgroup (N : LimitOpenNormalSubgroup p) (i : Idx p) : OpenNormalSubgroup GQ :=
  ⟨⟨fld N.toSubgroup i, isOpen_fld _ _⟩, (N.isNormal'.map _ (QuotientGroup.mk'_surjective _)).comap _⟩
theorem isContinuousCochain1_sec (i : Idx p) : IsContinuousCochain1 (sec i) :=
  ⟨⟨⟨_, (quoSeq_spec i.1).1 i.2⟩, MonoidHom.normal_ker _⟩, fun a j hj => by
    rw [sec, map_mul, show quoSeq i.1 i.2 j = 1 from hj, mul_one, sec]⟩

theorem mem_fld {K : Subgroup (𝔾 p)} {i : Idx p} (h : i.1.toSubgroup ≤ K) {x : GQ} {a : 𝔾 p}
    (e : quoSeq i.1 i.2 x = a) : x ∈ fld K i ↔ a ∈ K :=
  ⟨fun ⟨_, hb, e'⟩ => (mem_of_mk h (e'.trans e)).1 hb, fun ha => ⟨a, ha, e.symm⟩⟩

theorem seq_mem_fld {K : Subgroup (𝔾 p)} {N : LimitOpenNormalSubgroup p} (h : N.toSubgroup ≤ K) (s : ℕ → GQ) :
    (∀ᶠ m in NatHyperfilter, s m ∈ fld K (N, m)) ↔ ofSeq p s ∈ K :=
  (eventually_congr (((quoSeq_spec N).2 s).mono fun m e => mem_fld (i := (N, m)) h e)).trans eventually_const

theorem eventually_approximationUltrafilter_of {P : Idx p → Prop} (h : ∀ᶠ N : LimitOpenNormalSubgroup p in atBot, ∀ᶠ m in NatHyperfilter, P (N, m)) : ∀ᶠ i in ApproximationUltrafilter p, P i :=
  eventually_bind.2 (Ultrafilter.of_le _ h)
theorem eventually_AF_snd {P : ℕ → Prop} (h : ∀ᶠ m in NatHyperfilter, P m) : ∀ᶠ i : Idx p in ApproximationUltrafilter p, P i.2 := eventually_approximationUltrafilter_of (.of_forall fun _ => h)
theorem eventually_AF_fst_le (N : LimitOpenNormalSubgroup p) : ∀ᶠ i : Idx p in ApproximationUltrafilter p, i.1 ≤ N :=
  eventually_approximationUltrafilter_of ((eventually_le_atBot N).mono fun _ h => .of_forall fun _ => h)

structure Near (N : LimitOpenNormalSubgroup p) (i : Idx p) (a : 𝔾 p) (x : GQ) : Prop where
  le : i.1.toSubgroup ≤ N.toSubgroup
  eq : (a : 𝔾 p ⧸ N.toSubgroup) = sec i x

namespace Near
variable {N N' : LimitOpenNormalSubgroup p} {i : Idx p} {a b : 𝔾 p} {x y : GQ}
theorem of (l : i.1 ≤ N) (e : quoSeq i.1 i.2 x = a) : Near N i a x :=
  ⟨l, mk_le (N := i.1.toSubgroup) l (by rw [mk_sec, e])⟩
theorem one (l : i.1 ≤ N) : Near N i 1 1 := of l (map_one _)
theorem congr (h : Near N i a x) (e : (b : 𝔾 p ⧸ N.toSubgroup) = a) : Near N i b x := ⟨h.1, e.trans h.2⟩
theorem mul (h : Near N i a x) (k : Near N i b y) : Near N i (a * b) (x * y) :=
  (of (a := sec i x * sec i y) h.1 (by rw [map_mul, QuotientGroup.mk_mul, mk_sec, mk_sec])).congr
    (by simp only [QuotientGroup.mk_mul, h.2, k.2])
theorem inv (h : Near N i a x) : Near N i a⁻¹ x⁻¹ :=
  (of (a := (sec i x)⁻¹) h.1 (by rw [map_inv, QuotientGroup.mk_inv, mk_sec])).congr
    (by simp only [QuotientGroup.mk_inv, h.2])
theorem mono (h : Near N i a x) (l : N ≤ N') : Near N' i a x := ⟨h.1.trans l, mk_le (N := N.toSubgroup) l h.2⟩
theorem mem (h : Near N i a x) {K : Subgroup (𝔾 p)} (l : N.toSubgroup ≤ K) : a ∈ K ↔ x ∈ fld K i := by
  rw [mem_fld (h.1.trans l) (mk_sec i x).symm, mem_of_mk l h.2]
theorem diff (h : Near N i a x) (k : Near N i a y) : x⁻¹ * y ∈ fld N.toSubgroup i :=
  ((h.inv.mul k).mem le_rfl).1 (by simp)
theorem of_mem (l : i.1 ≤ N) (h : x ∈ fld N.toSubgroup i) : Near N i 1 x :=
  ⟨l, ((QuotientGroup.eq_one_iff _).2 ((mem (N := N) ⟨l, rfl⟩ le_rfl).2 h)).symm⟩
end Near

def Sub (X : Set (𝔾 p)) (Y : Idx p → Set GQ) : Prop :=
  ∀ N, ∀ᶠ i in ApproximationUltrafilter p, (∀ a ∈ X, ∃ x ∈ Y i, Near N i a x) ∧ ∀ x ∈ Y i, ∃ a ∈ X, Near N i a x

def SubAt (N : LimitOpenNormalSubgroup p) (X : Set (𝔾 p)) (Y : ℕ → Set GQ) : Prop :=
  (∀ a ∈ X, ∃ s : ℕ → GQ, (∀ᶠ m in NatHyperfilter, s m ∈ Y m) ∧ (ofSeq p s : 𝔾 p ⧸ N.toSubgroup) = a) ∧
    ∀ s : ℕ → GQ, (∀ᶠ m in NatHyperfilter, s m ∈ Y m) → ∃ a ∈ X, (ofSeq p s : 𝔾 p ⧸ N.toSubgroup) = a

theorem sub_of {X : Set (𝔾 p)} {Y : Idx p → Set GQ} (h : ∀ᶠ N : LimitOpenNormalSubgroup p in atBot, SubAt N X fun m => Y (N, m)) :
    Sub X Y := fun N₀ => eventually_approximationUltrafilter_of <| by
  filter_upwards [h, eventually_le_atBot N₀] with N h l
  refine .and ?_ (los fun s => Ultrafilter.eventually_imp.2 fun hs => ?_)
  · have : ∀ b ∈ QuotientGroup.mk '' X, ∀ᶠ m in NatHyperfilter, ∃ x ∈ Y (N, m), quoSeq N m x = b := by
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨s, hs, e⟩ := h.1 a ha
      filter_upwards [hs, (quoSeq_spec N).2 s] with m h1 h2 using ⟨_, h1, h2.trans e⟩
    filter_upwards [(Set.toFinite _).eventually_all.2 this] with m h a ha
    exact (h _ ⟨a, ha, rfl⟩).imp fun x h => ⟨h.1, .of l h.2⟩
  · obtain ⟨a, ha, e⟩ := h.2 s hs
    filter_upwards [(quoSeq_spec N).2 s] with m h2 using ⟨a, ha, .of l (h2.trans e)⟩

theorem subAt_lim {N : LimitOpenNormalSubgroup p} {n : 𝔾 p} (hn : n ∈ N) {X : Subgroup (𝔾 p)} {U : ℕ → Subgroup GQ}
    (h : ∀ a, a ∈ X ↔ n⁻¹ * a * n ∈ limSub p U) : SubAt N X fun m => U m := by
  have e : (n : 𝔾 p ⧸ N.toSubgroup) = 1 := (QuotientGroup.eq_one_iff _).2 hn
  refine ⟨fun a ha => ?_, fun s hs => ⟨n * ofSeq p s * n⁻¹, (h _).2 ?_, by simp [e]⟩⟩
  · obtain ⟨s, hs, h⟩ := exists_ofSeq_of_mem_limSub ((h a).1 ha) N.toOpenSubgroup
    exact ⟨s, .of_forall hs, (QuotientGroup.eq.2 h).symm.trans (by simp [e])⟩
  · simpa [mul_assoc] using ofSeq_mem_limSub (p := p) hs

theorem subAt_I (N : LimitOpenNormalSubgroup p) (w : Place p) : SubAt N w.I fun m => (placeSeq N w m).I := by
  obtain ⟨n, hn, e⟩ := placeSeq_spec N w
  exact subAt_lim hn fun a => by rw [← Place.I_ofSeq, ← Place.mem_I_smul, ← e]

theorem sub_I (w : Place p) : Sub (w.I : Set (𝔾 p)) fun i => (pl w i).I := sub_of (.of_forall fun N => subAt_I N w)

theorem sub_D (w : Place p) : Sub (w.D : Set (𝔾 p)) fun i => (pl w i).D := sub_of <| .of_forall fun N => by
  obtain ⟨n, hn, e⟩ := placeSeq_spec N w
  exact subAt_lim (U := fun m => (placeSeq N w m).D) hn fun a => by rw [← Place.D_ofSeq, ← Place.mem_D_smul, ← e]

theorem sub_fld (K : LimitField p) : Sub (K.toSubgroup : Set (𝔾 p)) fun i => fld K i := sub_of <| (ev_le K).mono fun N l =>
  ⟨fun a ha => (LimitField.exists_ofSeq N.toOpenSubgroup a).imp fun s h =>
    ⟨(seq_mem_fld l s).2 ((mem_of_mk l (QuotientGroup.eq.2 h)).1 ha), (QuotientGroup.eq.2 h).symm⟩,
    fun s h => ⟨_, (seq_mem_fld l s).1 h, rfl⟩⟩

theorem Sub.inter {X : Set (𝔾 p)} {Y : Idx p → Set GQ} (h : Sub X Y) (K : LimitField p) :
    Sub (X ∩ K.toSubgroup) fun i => Y i ∩ fld K i := fun N₀ => by
  obtain ⟨N, l, l₀⟩ := ((ev_le K).and (eventually_le_atBot N₀)).exists
  filter_upwards [h N] with i h
  exact ⟨fun a ha => (h.1 a ha.1).imp fun x r => ⟨⟨r.1, (r.2.mem l).1 ha.2⟩, r.2.mono l₀⟩,
    fun x hx => (h.2 x hx.1).imp fun a r => ⟨⟨r.1, (r.2.mem l).2 hx.2⟩, r.2.mono l₀⟩⟩

theorem sub_loc (K : LimitField p) (w : Place p) :
    Sub ((w.D ⊓ K.toSubgroup : Subgroup _) : Set (𝔾 p)) fun i => ↑((pl w i).D ⊓ fld K i) := (sub_D w).inter K

theorem sub_empty : Sub (∅ : Set (𝔾 p)) fun _ => ∅ := fun _ => by simp

theorem orbit_seq {K : Subgroup (𝔾 p)} {N : LimitOpenNormalSubgroup p} (l : N.toSubgroup ≤ K) (w : Place p) (u : ℕ → QPlace) :
    (∀ᶠ m in NatHyperfilter, ∃ g ∈ fld K (N, m), g • placeSeq N w m = u m) ↔ ∃ g ∈ K, g • w = Place.ofSeq p u := by
  obtain ⟨n, hn, e⟩ := placeSeq_spec N w
  generalize placeSeq N w = v at e; subst e
  constructor
  · intro h
    obtain ⟨s, hs⟩ := h.choice
    refine ⟨ofSeq p s * n⁻¹, mul_mem ((seq_mem_fld l s).1 (hs.mono fun _ h => h.1)) (inv_mem (l hn)), ?_⟩
    rw [mul_smul, inv_smul_smul, Place.ofSeq_smul]
    exact Place.ofSeq_congr (hs.mono fun _ h => h.2)
  · rintro ⟨g, hg, e⟩
    have := congrArg Place.char e
    simp only [Place.char_smul, Place.char_ofSeq] at this
    obtain ⟨s, hs⟩ := ((Germ.coe_eq.1 this).mono fun _ h => QPlace.exists_smul_eq h).choice
    have : (ofSeq p s)⁻¹ * (g * n) ∈ (Place.ofSeq p v).D := by
      rw [Place.mem_D, mul_smul, mul_smul, e, inv_smul_eq_iff, Place.ofSeq_smul, Place.ofSeq_congr hs]
    rw [Place.D_ofSeq] at this
    obtain ⟨d, hd, h⟩ := exists_ofSeq_of_mem_limSub this N.toOpenSubgroup
    have : ofSeq p (s * d) ∈ K := by
      convert mul_mem (mul_mem hg (l hn)) (l h) using 1
      rw [map_mul]; group
    filter_upwards [(seq_mem_fld l _).2 this, hs] with m h1 h2
    exact ⟨_, h1, by rw [Pi.mul_apply, mul_smul, QPlace.mem_D.1 (hd m), h2]⟩

theorem exists_smul_eq_of_eventually_placeSeq {K : Subgroup (𝔾 p)} {N : LimitOpenNormalSubgroup p} (l : N.toSubgroup ≤ K) {w u : Place p}
    (h : ∀ᶠ m in NatHyperfilter, ∃ g ∈ fld K (N, m), g • placeSeq N w m = placeSeq N u m) : ∃ g ∈ K, g • w = u := by
  obtain ⟨g, hg, e⟩ := (orbit_seq l w _).1 h
  obtain ⟨n, hn, e'⟩ := placeSeq_spec N u
  exact ⟨n * g, mul_mem (l hn) hg, by rw [mul_smul, e, ← e']⟩

theorem char_placeSeq (N : LimitOpenNormalSubgroup p) {w : Place p} {f : ℕ → ℕ} : (∀ᶠ m in NatHyperfilter, (placeSeq N w m).char = f m) ↔ w.char = f := by
  obtain ⟨n, -, e⟩ := placeSeq_spec N w
  conv_rhs => rw [e, Place.char_smul, Place.char_ofSeq]
  exact Germ.coe_eq.symm

theorem eventually_char_pl_eq (w : Place p) : ∀ᶠ i : Idx p in ApproximationUltrafilter p, (pl w i).char = Quot.out w.char i.2 :=
  eventually_approximationUltrafilter_of (.of_forall fun N => (char_placeSeq N).2 (Quot.out_eq _).symm)

theorem eventually_char_pl_eq_iff_mem_pPlaces (w : Place p) : ∀ᶠ i in ApproximationUltrafilter p, (pl w i).char = p ↔ w ∈ pPlaces p := eventually_approximationUltrafilter_of <| .of_forall fun N => by
  by_cases h : w ∈ pPlaces p
  · exact ((char_placeSeq N).2 h).mono fun _ e => iff_of_true e h
  · exact (Ultrafilter.eventually_not.2 (mt (char_placeSeq N (f := fun _ => p)).1 h)).mono fun _ e => iff_of_false e h

variable {ι : Type} [Finite ι]

def Out (K : Subgroup (𝔾 p)) (v : ι → Place p) : Set (𝔾 p) :=
  {x | x ∈ K ∧ ∃ w : Place p, (∀ i, ∀ g ∈ K, g • v i ≠ w) ∧ x ∈ w.I}

omit [Finite ι] in
theorem mem_out {K : Subgroup (𝔾 p)} {S : Set (Place p)} {v : ι → Place p} (hS : IsStable K S) (hv : IsReps K S v) {x : 𝔾 p} :
    x ∈ Out K v ↔ x ∈ K ∧ ∃ w ∉ S, x ∈ w.I :=
  and_congr_right fun _ => exists_congr fun w => and_congr_left fun _ =>
    ⟨fun h hw => let ⟨i, g, hg, e⟩ := hv.surj w hw; h i g hg e, fun h i g hg e => h (e ▸ hS g hg _ (hv.mem i))⟩

theorem sub_out (K : LimitField p) (v : ι → Place p) : Sub (Out K v) fun i => InertiaOutsidePlaces (fld K i) fun k => pl (v k) i := by
  refine sub_of <| (ev_le K).mono fun N l => ⟨?_, fun s hs => ⟨_, ⟨(seq_mem_fld l s).1 (hs.mono fun _ h => h.1), ?_⟩, rfl⟩⟩
  · rintro a ⟨ha, w, hw, hI⟩
    obtain ⟨s, hs, e⟩ := (subAt_I N w).1 a hI
    refine ⟨s, ?_, e⟩
    have := fun k => Ultrafilter.eventually_not.2 (mt (exists_smul_eq_of_eventually_placeSeq l (w := v k) (u := w)) fun ⟨g, hg, e⟩ => hw k g hg e)
    filter_upwards [hs, (seq_mem_fld l s).2 ((mem_of_mk l e).2 ha), eventually_all.2 this] with m h1 h2 h3
    exact ⟨h2, _, fun k g hg e => h3 k ⟨g, hg, e⟩, h1⟩
  · obtain ⟨u, hu⟩ := (hs.mono fun _ h => h.2).choice
    refine ⟨Place.ofSeq p u, fun k g hg e => ?_, by rw [Place.I_ofSeq]; exact ofSeq_mem_limSub (hu.mono fun _ h => h.2)⟩
    obtain ⟨m, h, g, hg, e⟩ := (hu.and ((orbit_seq l _ _).2 ⟨g, hg, e⟩)).exists
    exact h.1 k g hg e

theorem ev_qLevel {K : LimitField p} {S : Set (Place p)} {v : ι → Place p} (hK : TotallyComplex K.toSubgroup)
    (hS : IsLevel K S) (hv : IsReps K S v) : ∀ᶠ i in ApproximationUltrafilter p, QLevel p (fld K.toSubgroup i) fun k => pl (v k) i := by
  refine eventually_approximationUltrafilter_of <| (ev_le K).mono fun N l => ?_
  have h1 : ∀ᶠ m in NatHyperfilter, ∀ g : GQ, g * Qb.conj * g⁻¹ ∉ fld K.toSubgroup (N, m) := los fun s =>
    Ultrafilter.eventually_not.2 fun h => hK (ofSeq p s) (by
      have := (seq_mem_fld l (s * (fun _ => Qb.conj) * s⁻¹)).1 h
      rwa [map_mul, map_mul, map_inv] at this)
  have h2 : ∀ᶠ m in NatHyperfilter, ∀ a b, (∃ g ∈ fld K.toSubgroup (N, m), g • placeSeq N (v a) m = placeSeq N (v b) m) → a = b :=
    eventually_all.2 fun a => eventually_all.2 fun b => Ultrafilter.eventually_imp.2 fun h =>
      let ⟨g, hg, e⟩ := exists_smul_eq_of_eventually_placeSeq l h; .of_forall fun _ => hv.inj a b g hg e
  have h3 : ∀ᶠ m in NatHyperfilter, ∀ w : QPlace, w.char = p → ∃ a, ∃ g ∈ fld K.toSubgroup (N, m), g • placeSeq N (v a) m = w :=
    los fun u => Ultrafilter.eventually_imp.2 fun h => by
      obtain ⟨a, h⟩ := hv.surj (Place.ofSeq p u) (hS.pPlaces_subset ((Place.char_ofSeq u).trans (Germ.coe_eq.2 h)))
      exact ((orbit_seq l _ _).2 h).mono fun _ h => ⟨a, h⟩
  filter_upwards [h1, h2, h3] with m h1 h2 h3
  exact ⟨isOpen_fld _ _, h1, fun a b g hg e => h2 a b ⟨g, hg, e⟩, h3⟩

theorem ev_sec {X : Type} {f : 𝔾 p → X} (s : IsContinuousCochain1 f) {F : ℕ → GQ → X}
    (h : ∀ s : ℕ → GQ, ∀ᶠ m in NatHyperfilter, F m (s m) = f (ofSeq p s)) : ∀ᶠ i : Idx p in ApproximationUltrafilter p, ∀ x, F i.2 x = f (sec i x) :=
  eventually_approximationUltrafilter_of <| s.ev.mono fun N hN => los fun s => by
    filter_upwards [h s, (quoSeq_spec N).2 s] with m a b
    exact a.trans (hN.eq ((mk_sec (N, m) _).trans b).symm)

theorem ev_fld_field (M : GaloisSeq p) : ∀ᶠ i : Idx p in ApproximationUltrafilter p, fld M.field.toSubgroup i = M.U i.2 :=
  eventually_approximationUltrafilter_of <| (ev_le M.field).mono fun N l => by
    simp only [SetLike.ext_iff, iff_iff_implies_and_implies]
    have := fun s => (seq_mem_fld l s).trans (M.ofSeq_mem_field s)
    exact los fun s => .and (Ultrafilter.eventually_imp.2 (this s).1) (Ultrafilter.eventually_imp.2 (this s).2)

theorem ev_frob (w : Place p) (N₀ : LimitOpenNormalSubgroup p) : ∀ᶠ i in ApproximationUltrafilter p, ∃ a x, w.IsFrobQ a ∧ (pl w i).IsFrob x ∧ Near N₀ i a x :=
  eventually_approximationUltrafilter_of <| (eventually_le_atBot N₀).mono fun N l => by
    obtain ⟨n, hn, e⟩ := placeSeq_spec N w
    choose s hs using fun m => (placeSeq N w m).exists_isFrob
    filter_upwards [(quoSeq_spec N).2 s] with m h
    have e1 : (n : 𝔾 p ⧸ N.toSubgroup) = 1 := (QuotientGroup.eq_one_iff _).2 hn
    exact ⟨n * ofSeq p s * n⁻¹, s m, ⟨n, _, s, e, hs, by rw [inv_mul_cancel]; exact one_mem _⟩, hs m, .of l (h.trans (by simp [e1]))⟩

theorem Sub.relIndex {H : Subgroup (𝔾 p)} {U : Idx p → Subgroup GQ} (h : Sub (H : Set (𝔾 p)) fun i => U i) (L : LimitField p) :
    ∀ᶠ i in ApproximationUltrafilter p, (fld L.toSubgroup i).relIndex (U i) = L.toSubgroup.relIndex H := by
  obtain ⟨N, l⟩ := (ev_le L).exists
  filter_upwards [h N] with i h
  choose f fH fN using fun x : U i => h.2 x x.2
  refine Nat.card_congr (Equiv.ofBijective (Quotient.map' (fun x => (⟨f x, fH x⟩ : H)) fun x y r => ?_) ⟨?_, ?_⟩)
  · rw [QuotientGroup.leftRel_apply] at r ⊢
    exact (((fN x).inv.mul (fN y)).mem l).2 r
  · rintro ⟨x⟩ ⟨y⟩ e
    have := QuotientGroup.eq.1 e
    exact QuotientGroup.eq.2 ((((fN x).inv.mul (fN y)).mem l).1 this)
  · rintro ⟨a⟩
    obtain ⟨x, hx, r⟩ := h.1 a a.2
    exact ⟨QuotientGroup.mk ⟨x, hx⟩, QuotientGroup.eq.2 ((((fN ⟨x, hx⟩).inv.mul r).mem l).2 (by simp))⟩

end ArtinSoluble.PoitouTate₃
