import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.OpenSubgroups
noncomputable section
namespace ArtinSoluble
open Filter Topology

abbrev NatHyperfilter : Ultrafilter ℕ := hyperfilter ℕ

def ulim {X : Type*} [TopologicalSpace X] (x : ℕ → X) : X := (NatHyperfilter.map x).lim

theorem tendsto_ultralimit {X : Type*} [TopologicalSpace X] [CompactSpace X] (x : ℕ → X) :
    Tendsto x NatHyperfilter (𝓝 (ulim x)) := (NatHyperfilter.map x).le_nhds_lim

theorem ulim_eq_of_tendsto {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] {x : ℕ → X} {a : X}
    (h : Tendsto x NatHyperfilter (𝓝 a)) : ulim x = a := tendsto_nhds_unique (tendsto_ultralimit x) h

theorem ultralimit_congr₂ {X : Type*} [TopologicalSpace X] {x y : ℕ → X} (h : ∀ᶠ m in NatHyperfilter, x m = y m) :
    ulim x = ulim y := congrArg Ultrafilter.lim (Ultrafilter.coe_injective (Filter.map_congr h))

theorem eventually_apply_ultralimit {X Y : Type*} [TopologicalSpace X] [CompactSpace X] {π : X → Y}
    (h : IsLocallyConstant π) (x : ℕ → X) : ∀ᶠ m in NatHyperfilter, π (x m) = π (ulim x) :=
  (tendsto_ultralimit x).eventually (h.eventually_eq _)

structure GaloisSeq (p : ℕ) where
  U : ℕ → Subgroup GQ
  normal : ∀ m, (U m).Normal
  isOpen : ∀ m, IsOpen (U m : Set GQ)
  bdd_index : ∃ B, ∀ m, (U m).index ≤ B
  bdd_ram : ∃ B, ∀ m, ∃ T : Finset ℕ, T.card ≤ B ∧ ∀ v : QPlace, v.char ∉ T → v.I ≤ U m
  pro_p : ∃ N : Subgroup GQ, IsOpen (N : Set GQ) ∧ ∀ m, ∀ g ∈ N, ∃ n : ℕ, g ^ p ^ n ∈ U m

attribute [instance] GaloisSeq.normal

def aeSub {G : Type*} [Group G] (U : ℕ → Subgroup G) : Subgroup (ℕ → G) where
  carrier := {s | ∀ᶠ m in NatHyperfilter, s m ∈ U m}
  mul_mem' ha hb := (ha.and hb).mono fun _ h => mul_mem h.1 h.2
  one_mem' := .of_forall fun _ => one_mem _
  inv_mem' h := Eventually.mono h fun _ h => inv_mem h

@[simp] theorem mem_aeSub {G : Type*} [Group G] {U : ℕ → Subgroup G} {s : ℕ → G} :
    s ∈ aeSub U ↔ ∀ᶠ m in NatHyperfilter, s m ∈ U m := Iff.rfl

instance {G : Type*} [Group G] (U : ℕ → Subgroup G) [h : ∀ m, (U m).Normal] : (aeSub U).Normal :=
  ⟨fun _ hn g => Eventually.mono hn fun m hm => (h m).conj_mem _ hm (g m)⟩

variable {p : ℕ}

def GaloisSeq.const (p : ℕ) (N : Subgroup GQ) [hn : N.Normal] (hN : IsOpen (N : Set GQ)) : GaloisSeq p where
  U _ := N
  normal _ := hn
  isOpen _ := hN
  bdd_index := ⟨_, fun _ => le_rfl⟩
  bdd_ram := by
    obtain ⟨n, h⟩ := QPlace.exists_ram_bound hN
    exact ⟨_, fun _ => ⟨Finset.Iic n, le_rfl, fun v hv => h v (by simpa using hv)⟩⟩
  pro_p := ⟨N, hN, fun _ g hg => ⟨0, pow_mem hg _⟩⟩

def GaloisSeq.inf (M M' : GaloisSeq p) : GaloisSeq p where
  U m := M.U m ⊓ M'.U m
  normal _ := inferInstance
  isOpen m := (M.isOpen m).inter (M'.isOpen m)
  bdd_index := by
    obtain ⟨B, h⟩ := M.bdd_index
    obtain ⟨B', h'⟩ := M'.bdd_index
    exact ⟨B * B', fun m => Subgroup.index_inf_le.trans (Nat.mul_le_mul (h m) (h' m))⟩
  bdd_ram := by
    obtain ⟨B, h⟩ := M.bdd_ram
    obtain ⟨B', h'⟩ := M'.bdd_ram
    refine ⟨B + B', fun m => ?_⟩
    obtain ⟨T, h1, h2⟩ := h m
    obtain ⟨T', h1', h2'⟩ := h' m
    refine ⟨T ∪ T', (Finset.card_union_le _ _).trans (by omega), fun v hv => ?_⟩
    rw [Finset.notMem_union] at hv
    exact le_inf (h2 v hv.1) (h2' v hv.2)
  pro_p := by
    obtain ⟨N, o, h⟩ := M.pro_p
    obtain ⟨N', o', h'⟩ := M'.pro_p
    refine ⟨N ⊓ N', o.inter o', fun m g hg => ?_⟩
    obtain ⟨a, ha⟩ := h m g hg.1
    obtain ⟨b, hb⟩ := h' m g hg.2
    refine ⟨a + b, Subgroup.mem_inf.2 ⟨?_, ?_⟩⟩
    · rw [pow_add, pow_mul]; exact pow_mem ha _
    · rw [pow_add, pow_mul']; exact pow_mem hb _

def GaloisSeq.Gal (M : GaloisSeq p) : Type := (ℕ → GQ) ⧸ aeSub M.U
instance (M : GaloisSeq p) : Group M.Gal := inferInstanceAs (Group (_ ⧸ _))
instance (M : GaloisSeq p) : TopologicalSpace M.Gal := ⊥
instance (M : GaloisSeq p) : DiscreteTopology M.Gal := ⟨rfl⟩
instance (M : GaloisSeq p) : Finite M.Gal := by
  obtain ⟨B, hB⟩ := M.bdd_index
  have := fun m => (M.U m).quotient_finite_of_isOpen (M.isOpen m)
  let e : ∀ m, GQ ⧸ M.U m ↪ Fin B := fun m => (Finite.equivFin _).toEmbedding.trans (Fin.castLEEmb (hB m))
  refine Finite.of_injective (α := (ℕ → GQ) ⧸ aeSub M.U) (fun x => ulim fun m => e m (x.out m : GQ)) fun x y h => ?_
  rw [← QuotientGroup.out_eq' x, ← QuotientGroup.out_eq' y, QuotientGroup.eq, mem_aeSub]
  filter_upwards [eventually_apply_ultralimit (.of_discrete id) fun m => e m (x.out m : GQ),
    eventually_apply_ultralimit (.of_discrete id) fun m => e m (y.out m : GQ)] with m a b
  exact QuotientGroup.eq.1 ((e m).injective (a.trans (h.trans b.symm)))

def GaloisSeq.diag (p : ℕ) : (ℕ → GQ) →* ∀ M : GaloisSeq p, M.Gal :=
  MonoidHom.pi fun M => QuotientGroup.mk' (aeSub M.U)

instance : CompactSpace (GaloisSeq.diag p).range.topologicalClosure :=
  isCompact_iff_compactSpace.mp (Subgroup.isClosed_topologicalClosure _).isCompact

def limitGrp (p : ℕ) : ProfiniteGrp.{0} := .of (GaloisSeq.diag p).range.topologicalClosure

def 𝔾 (p : ℕ) : Type := limitGrp p
instance : Group (𝔾 p) := (limitGrp p).group
instance : TopologicalSpace (𝔾 p) := (limitGrp p).toProfinite.toTop.str
instance : IsTopologicalGroup (𝔾 p) := (limitGrp p).isTopologicalGroup
instance : T2Space (𝔾 p) := inferInstanceAs (T2Space (limitGrp p))
instance : TotallyDisconnectedSpace (𝔾 p) := inferInstanceAs (TotallyDisconnectedSpace (limitGrp p))
instance : CompactSpace (𝔾 p) := inferInstanceAs (CompactSpace (limitGrp p))

abbrev LimitField (p : ℕ) : Type := OpenSubgroup (𝔾 p)

def ofSeq (p : ℕ) : (ℕ → GQ) →* 𝔾 p :=
  (GaloisSeq.diag p).codRestrict (GaloisSeq.diag p).range.topologicalClosure
    fun s => Subgroup.le_topologicalClosure _ ⟨s, rfl⟩

theorem denseRange_ofSeq (p : ℕ) : DenseRange (ofSeq p) := by
  intro g
  refine (closure_subtype (x := g)).2 (closure_mono ?_ g.2)
  rintro _ ⟨s, rfl⟩
  exact ⟨_, ⟨s, rfl⟩, rfl⟩

def GaloisSeq.proj (M : GaloisSeq p) : 𝔾 p →ₜ* M.Gal where
  toFun g := g.1 M
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_apply M).comp continuous_subtype_val

def GaloisSeq.field (M : GaloisSeq p) : LimitField p :=
  ⟨M.proj.toMonoidHom.ker, (isOpen_discrete {1}).preimage M.proj.continuous⟩

instance (M : GaloisSeq p) : M.field.toSubgroup.Normal := MonoidHom.normal_ker _

theorem GaloisSeq.ofSeq_mem_field (M : GaloisSeq p) (s : ℕ → GQ) :
    ofSeq p s ∈ M.field ↔ ∀ᶠ m in NatHyperfilter, s m ∈ M.U m := QuotientGroup.eq_one_iff (N := aeSub M.U) s

theorem ofSeq_congr {s t : ℕ → GQ} (h : ∀ᶠ m in NatHyperfilter, s m = t m) : ofSeq p s = ofSeq p t :=
  Subtype.ext <| funext fun M => (QuotientGroup.eq (s := aeSub M.U) (a := s) (b := t)).2 <|
    h.mono fun m hm => by simp [hm]

theorem LimitField.eventually_mem (K : LimitField p) (g : 𝔾 p) : ∀ᶠ x in 𝓝 g, g⁻¹ * x ∈ K :=
  (K.isOpen.preimage (continuous_const_mul g⁻¹)).mem_nhds (by simp)

theorem LimitField.exists_ofSeq (K : LimitField p) (g : 𝔾 p) : ∃ s, g⁻¹ * ofSeq p s ∈ K :=
  (denseRange_ofSeq p).mem_nhds (K.eventually_mem g)

theorem LimitField.le_of_ofSeq {K L : LimitField p} (h : ∀ s, ofSeq p s ∈ K → ofSeq p s ∈ L) : K ≤ L := by
  intro g hg
  obtain ⟨s, hs⟩ := LimitField.exists_ofSeq (K ⊓ L) g
  rw [OpenSubgroup.mem_inf] at hs
  simpa using mul_mem (h s (by simpa using mul_mem hg hs.1)) (inv_mem hs.2)

theorem GaloisSeq.field_inf (M M' : GaloisSeq p) : (M.inf M').field = M.field ⊓ M'.field := by
  have h : ∀ s, ofSeq p s ∈ (M.inf M').field ↔ ofSeq p s ∈ M.field ⊓ M'.field := fun s => by
    simp only [OpenSubgroup.mem_inf, GaloisSeq.ofSeq_mem_field, ← eventually_and]; rfl
  exact le_antisymm (LimitField.le_of_ofSeq fun s => (h s).1) (LimitField.le_of_ofSeq fun s => (h s).2)

theorem GaloisSeq.exists_field_subset {V : Set (𝔾 p)} (h : V ∈ 𝓝 1) :
    ∃ M : GaloisSeq p, (M.field : Set (𝔾 p)) ⊆ V := by
  classical
  obtain ⟨W, hW, hV⟩ := (mem_nhds_induced Subtype.val (1 : (GaloisSeq.diag p).range.topologicalClosure) V).1 h
  rw [nhds_pi, Filter.mem_pi'] at hW
  obtain ⟨I, t, ht, hI⟩ := hW
  have key : ∀ I : Finset (GaloisSeq p), ∃ M : GaloisSeq p, ∀ N ∈ I, M.field ≤ N.field := fun I => by
    induction I using Finset.induction_on with
    | empty => exact ⟨.const p ⊤ isOpen_univ, by simp⟩
    | insert N I _ ih =>
      obtain ⟨M, hM⟩ := ih
      refine ⟨N.inf M, ?_⟩
      rw [Finset.forall_mem_insert, GaloisSeq.field_inf]
      exact ⟨inf_le_left, fun N h => inf_le_right.trans (hM N h)⟩
  obtain ⟨M, hM⟩ := key I
  refine ⟨M, fun g hg => hV (hI fun N hN => ?_)⟩
  have e : g.1 N = 1 := hM N hN hg
  exact e ▸ mem_of_mem_nhds (ht N)

attribute [irreducible] limitGrp ofSeq GaloisSeq.proj

def limFun (p : ℕ) {X : Type*} [TopologicalSpace X] [Nonempty X] (f : ℕ → GQ → X) (g : 𝔾 p) : X :=
  limUnder (comap (ofSeq p) (𝓝 g)) fun s => ulim fun m => f m (s m)

theorem limFun_spec {X ι : Type*} {Y : ι → Type*} [TopologicalSpace X] [Nonempty X] [CompactSpace X]
    [T2Space X] (f : ℕ → GQ → X) (π : ∀ i, X → Y i) (hπ : ∀ i, IsLocallyConstant (π i))
    (hinj : ∀ x y, (∀ i, π i x = π i y) → x = y)
    (hf : ∀ i, ∃ M : GaloisSeq p, ∀ᶠ m in NatHyperfilter, ∀ a b, a⁻¹ * b ∈ M.U m → π i (f m a) = π i (f m b)) :
    Continuous (limFun p f) ∧ ∀ s, limFun p f (ofSeq p s) = ulim fun m => f m (s m) := by
  choose M hM using hf
  let F : (ℕ → GQ) → X := fun s => ulim fun m => f m (s m)
  have conv : ∀ {α : Type} (l : Filter α) (u : α → X) (x : X), (∀ i, ∀ᶠ a in l, π i (u a) = π i x) →
      Tendsto u l (𝓝 x) := fun l u x h =>
    tendsto_nhds_of_unique_mapClusterPt fun y hy => hinj _ _ fun i => by
      obtain ⟨a, h1, h2⟩ := ((hy.frequently ((hπ i).eventually_eq y)).and_eventually (h i)).exists
      exact h1.symm.trans h2
  have h1 : ∀ i g s t, g⁻¹ * ofSeq p s ∈ (M i).field → g⁻¹ * ofSeq p t ∈ (M i).field →
      π i (F s) = π i (F t) := by
    intro i g s t hs ht
    have : ofSeq p (s⁻¹ * t) ∈ (M i).field := by simpa [mul_assoc] using mul_mem (inv_mem hs) ht
    obtain ⟨m, a, b, c, d⟩ := ((((M i).ofSeq_mem_field _).1 this).and ((hM i).and
      ((eventually_apply_ultralimit (hπ i) fun m => f m (s m)).and
        (eventually_apply_ultralimit (hπ i) fun m => f m (t m))))).exists
    exact c.symm.trans ((b _ _ a).trans d)
  have h2 : ∀ g i s, g⁻¹ * ofSeq p s ∈ (M i).field → π i (F s) = π i (limFun p f g) := by
    intro g
    have : (comap (ofSeq p) (𝓝 g)).NeBot := comap_neBot fun t ht => (denseRange_ofSeq p).mem_nhds ht
    obtain ⟨x, hx⟩ := exists_clusterPt_of_compactSpace (map F (comap (ofSeq p) (𝓝 g)))
    have ev := fun i => ((M i).field.eventually_mem g).comap (ofSeq p)
    have k : ∀ i s, g⁻¹ * ofSeq p s ∈ (M i).field → π i (F s) = π i x := fun i s hs => by
      obtain ⟨t, a, b⟩ := ((MapClusterPt.frequently hx ((hπ i).eventually_eq x)).and_eventually (ev i)).exists
      exact (h1 i g s t hs b).trans a
    have e : limFun p f g = x := (conv _ F x fun i => (ev i).mono (k i)).limUnder_eq
    rwa [e]
  refine ⟨continuous_iff_continuousAt.2 fun g => conv _ _ _ fun i => ?_,
    fun s => hinj _ _ fun i => (h2 _ i s (by simp)).symm⟩
  filter_upwards [(M i).field.eventually_mem g] with x hx
  obtain ⟨s, hs⟩ := (M i).field.exists_ofSeq x
  rw [← h2 x i s hs, h2 g i s (by simpa [mul_assoc] using mul_mem hx hs)]

theorem limFun_id_spec (p : ℕ) : Continuous (limFun p fun _ g => g) ∧
    ∀ s, limFun p (fun _ g => g) (ofSeq p s) = ulim s := by
  refine limFun_spec _ (fun (N : OpenNormalSubgroup GQ) (g : GQ) => (g : GQ ⧸ N.toSubgroup))
    (fun N => ?_) (fun x y h => ?_) fun N => ⟨.const p N.toSubgroup N.isOpen,
      .of_forall fun _ _ _ h => QuotientGroup.eq.2 h⟩
  · have := QuotientGroup.discreteTopology (N := N.toSubgroup) N.isOpen
    exact (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk
  · by_contra hne
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (isOpen_ne (x := x⁻¹ * y)) (fun e => hne (inv_mul_eq_one.1 e.symm))
    exact hN (QuotientGroup.eq.1 (h N)) rfl

def toAbsoluteGalois (p : ℕ) : 𝔾 p →ₜ* GQ where
  toFun := limFun p fun _ g => g
  map_one' := by rw [← (ofSeq p).map_one, (limFun_id_spec p).2]; exact ulim_eq_of_tendsto tendsto_const_nhds
  map_mul' := by
    obtain ⟨hc, h⟩ := limFun_id_spec p
    refine fun a b => (denseRange_ofSeq p).induction_on₂ (p := fun a b => limFun p (fun _ g => g) (a * b) =
      limFun p (fun _ g => g) a * limFun p (fun _ g => g) b)
      (isClosed_eq (hc.comp continuous_mul) (hc.fst'.mul hc.snd')) (fun s t => ?_) a b
    simp only [← map_mul, h]
    exact ulim_eq_of_tendsto ((tendsto_ultralimit s).mul (tendsto_ultralimit t))
  continuous_toFun := (limFun_id_spec p).1

theorem toAbsGaloisRat_ofSeq (s : ℕ → GQ) : toAbsoluteGalois p (ofSeq p s) = ulim s := (limFun_id_spec p).2 s

def ofAbsGaloisRat (p : ℕ) : GQ →* 𝔾 p := (ofSeq p).comp (Pi.constMonoidHom ℕ GQ)

@[simp] theorem toAbsGaloisRat_ofAbsGaloisRat (g : GQ) : toAbsoluteGalois p (ofAbsGaloisRat p g) = g := 
  (toAbsGaloisRat_ofSeq _).trans (ulim_eq_of_tendsto tendsto_const_nhds)

def limSub (p : ℕ) (U : ℕ → Subgroup GQ) : Subgroup (𝔾 p) :=
  ((aeSub U).map (ofSeq p)).topologicalClosure

variable {U V : ℕ → Subgroup GQ} {s : ℕ → GQ} {g : 𝔾 p}

theorem isClosed_limSub (U : ℕ → Subgroup GQ) : IsClosed (limSub p U : Set (𝔾 p)) := isClosed_closure

theorem ofSeq_mem_limSub (h : ∀ᶠ m in NatHyperfilter, s m ∈ U m) : ofSeq p s ∈ limSub p U :=
  subset_closure ⟨s, h, rfl⟩

theorem limSub_subset {C : Set (𝔾 p)} (hC : IsClosed C) (h : ∀ s : ℕ → GQ, (∀ m, s m ∈ U m) → ofSeq p s ∈ C) :
    (limSub p U : Set (𝔾 p)) ⊆ C := by
  classical
  refine closure_minimal ?_ hC
  rintro _ ⟨s, hs, rfl⟩
  rw [ofSeq_congr (t := fun m => if s m ∈ U m then s m else 1) (Eventually.mono hs fun m hm => (if_pos hm).symm)]
  exact h _ fun m => by split_ifs with h; exacts [h, one_mem _]

theorem limSub_mono (h : ∀ᶠ m in NatHyperfilter, U m ≤ V m) : limSub p U ≤ limSub p V :=
  limSub_subset (isClosed_limSub V) fun _ hs => ofSeq_mem_limSub (h.mono fun m hm => hm (hs m))

theorem conj_mem_limSub (h : ∀ᶠ m in NatHyperfilter, ∀ x ∈ U m, s m * x * (s m)⁻¹ ∈ V m) (hg : g ∈ limSub p U) :
    ofSeq p s * g * (ofSeq p s)⁻¹ ∈ limSub p V :=
  limSub_subset ((isClosed_limSub V).preimage (IsTopologicalGroup.continuous_conj (ofSeq p s)))
    (fun t ht => by
      simpa using ofSeq_mem_limSub (p := p) (U := V) (s := s * t * s⁻¹) (h.mono fun m hm => hm _ (ht m))) hg

theorem exists_ofSeq_of_mem_limSub (hg : g ∈ limSub p U) (K : LimitField p) :
    ∃ s : ℕ → GQ, (∀ m, s m ∈ U m) ∧ g⁻¹ * ofSeq p s ∈ K := by
  by_contra! h
  exact limSub_subset (K.isOpen.preimage (continuous_const_mul g⁻¹)).isClosed_compl h hg (by simp)

theorem mem_of_forall_galoisSeq {C : Set (𝔾 p)} (hC : IsClosed C)
    (h : ∀ M : GaloisSeq p, ∃ x ∈ C, g⁻¹ * x ∈ M.field) : g ∈ C := by
  by_contra hg
  obtain ⟨M, hM⟩ := GaloisSeq.exists_field_subset
    ((hC.isOpen_compl.preimage (continuous_const_mul g)).mem_nhds (x := 1) (by simpa using hg))
  obtain ⟨x, hx, h⟩ := h M
  exact hM h (by simpa using hx)

end ArtinSoluble
