import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.CochainTransfer
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.RelaxedConditions
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.PoitouTate
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.PoitouTate₃
open Filter
variable {p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M] {ι : Type}

theorem sys (p : ℕ) [Fact p.Prime] : IsInvSystem p (numberFieldLocalInvariant p) := by
  rw [numberFieldLocalInvariant, dif_pos (ClassicalResults.poitouTate p)]; exact (ClassicalResults.poitouTate p).choose_spec

theorem localDuality_numberField (K : Subgroup (𝔾 p)) (w : Place p) (i : Idx p) :
    LocalDuality (ratCyclotomicCharacter p) ((pl w i).D ⊓ fld K i) (numberFieldLocalInvariant p (fld K i) (pl w i)) := (sys p).loc _ (isOpen_fld K i) _

abbrev triv (G M : Type) [AddCommGroup M] : G → M →+ M := fun _ => .id M

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {N : Subgroup G} {f : G → M}

theorem oneCoboundary_triv_iff : OneCoboundary (triv G M) N f ↔ ∀ a ∈ N, f a = 0 := by simp [OneCoboundary]

theorem Z1.conj (z : Z1 (triv G M) N f) {g x : G} (hg : g ∈ N) (hx : x ∈ N) : f (g⁻¹ * x * g) = f x := by
  have h := z.2 g hg (g⁻¹ * x * g) (mul_mem (mul_mem (inv_mem hg) hx) hg)
  rw [show g * (g⁻¹ * x * g) = x * g by group, z.2 x hx g hg, add_comm] at h
  exact (add_left_cancel h).symm

theorem Z1.exists_ker [Finite M] (t : IsTorsionKilledByPow p M) (o : IsOpen (N : Set G)) (z : Z1 (triv G M) N f) :
    ∃ W : Subgroup G, (∀ x, x ∈ W ↔ x ∈ N ∧ f x = 0) ∧ IsGalPExt p N W ∧ W.relIndex N ≤ Nat.card M := by
  let φ : N →* Multiplicative M := .mk' (fun x => .ofAdd (f x)) fun a b => z.2 a a.2 b b.2
  have e : ∀ x, x ∈ φ.ker.map N.subtype ↔ x ∈ N ∧ f x = 0 := fun x =>
    ⟨by rintro ⟨y, h, rfl⟩; exact ⟨y.2, h⟩, fun h => ⟨⟨x, h.1⟩, h.2, rfl⟩⟩
  refine ⟨_, e, ⟨?_, Subgroup.map_subtype_le _, ?_, t.imp fun n t h hh => ⟨⟨h, hh⟩ ^ p ^ n, (map_pow φ _ _).trans (t (f h)), rfl⟩⟩, ?_⟩
  · rw [show (φ.ker.map N.subtype : Set G) = ↑N ∩ {x | f x = 0} from Set.ext e]
    exact o.inter (z.1.isLocallyConstant.isOpen_fiber 0)
  · rintro h hh _ ⟨u, hu, rfl⟩
    exact ⟨_, φ.normal_ker.conj_mem u hu ⟨h, hh⟩, rfl⟩
  · rw [Subgroup.relIndex, Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective N.subtype_injective, Subgroup.index_ker]
    exact φ.range.card_le_card_group
end

def Far (l : ι → ℕ) : Set GQ := {x | ∃ u : QPlace, (∀ k, u.char ≠ l k) ∧ x ∈ u.I}

theorem far_out {U : Subgroup GQ} {v : ι → QPlace} {x : GQ} (h : x ∈ Far fun k => (v k).char) (hx : x ∈ U) : x ∈ InertiaOutsidePlaces U v :=
  ⟨hx, h.imp fun _ h => ⟨fun k g _ e => h.1 k (by rw [← e, QPlace.char_smul]), h.2⟩⟩

def _root_.ArtinSoluble.GaloisSeq.on (V : GaloisSeq p) : LimitOpenNormalSubgroup p := ⟨V.field, inferInstance⟩

theorem exists_on_le (N : LimitField p) : ∃ V : GaloisSeq p, V.field ≤ N := GaloisSeq.exists_field_subset N.mem_nhds_one

theorem exists_seq_ker [Fintype ι] [Finite M] (t : IsTorsionKilledByPow p M) (V : GaloisSeq p) (l : ℕ → ι → ℕ) (F : ℕ → GQ → M)
    (z : ∀ m, Z1 (triv GQ M) (V.U m) (F m)) (h : ∀ m, ∀ j ∈ Far (l m), j ∈ V.U m → F m j = 0) :
    ∃ V' : GaloisSeq p, ∀ m, ∀ x ∈ V'.U m, F m x = 0 := by
  classical
  choose W e g c using fun m => (z m).exists_ker t (V.isOpen m)
  have fq := fun m => (W m).quotient_finite_of_isOpen (g m).isOpen
  have fi : ∀ m, (W m).FiniteIndex := fun m => Subgroup.finiteIndex_of_finite_quotient
  refine ⟨⟨fun m => (W m).normalCore, fun _ => inferInstance, fun m => Subgroup.isOpen_of_isClosed_of_finiteIndex _
    (Subgroup.normalCore_isClosed _ (Subgroup.isClosed_of_isOpen _ (g m).isOpen)), ?_, ?_, ?_⟩,
    fun m x hx => ((e m x).1 (Subgroup.normalCore_le _ hx)).2⟩
  · obtain ⟨B, hB⟩ := V.bdd_index
    refine ⟨(Nat.card M * B).factorial, fun m => le_trans ?_ (Nat.factorial_le (Nat.mul_le_mul (c m) (hB m)))⟩
    rw [Subgroup.relIndex_mul_index (g m).le, Subgroup.normalCore_eq_ker, Subgroup.index_ker, Subgroup.index_eq_card, ← Nat.card_perm]
    exact Subgroup.card_le_card_group _
  · obtain ⟨B, hB⟩ := V.bdd_ram
    refine ⟨B + Fintype.card ι, fun m => ?_⟩
    obtain ⟨T, h1, h2⟩ := hB m
    refine ⟨T ∪ Finset.univ.image (l m), (Finset.card_union_le _ _).trans (add_le_add h1 Finset.card_image_le), fun u hu x hx b => ?_⟩
    rw [Finset.notMem_union] at hu
    have := (V.normal m).conj_mem x (h2 u hu.1 hx) b
    refine (e m _).2 ⟨this, h m _ ⟨b • u, fun k hk => hu.2 ?_, QPlace.mem_I_smul.2 (by simpa [mul_assoc] using hx)⟩ this⟩
    exact Finset.mem_image.2 ⟨k, Finset.mem_univ _, by rw [← hk, QPlace.char_smul]⟩
  · refine V.pro_p.imp fun N hN => ⟨hN.1, fun m x hx => ?_⟩
    obtain ⟨a, ha⟩ := hN.2 m x hx
    obtain ⟨n, hn⟩ := (g m).pow_mem
    exact ⟨a + n, fun b => by rw [pow_add, pow_mul, ← conj_pow]; exact hn _ ((V.normal m).conj_mem _ ha b)⟩

theorem kills_limit [Finite M] (t : IsTorsionKilledByPow p M) {K : LimitField p} {S : Set (Place p)} (hS : IsPrimeSet K S) :
    ∃ N : LimitOpenNormalSubgroup p, N.toSubgroup ≤ K ∧ ∀ f, Z1 (triv _ M) K.toSubgroup f → (∀ w ∉ S, ∀ x ∈ w.I, x ∈ K → f x = 0) → ∀ x ∈ N, f x = 0 := by
  obtain ⟨N, l, h⟩ := ((ev_le K).and ((finite_pExt hS (Nat.card M)).eventually_all.2 fun L _ => ev_le L)).exists
  refine ⟨N, l, fun f z u x hx => ?_⟩
  obtain ⟨W, e, g, c⟩ := z.exists_ker t K.isOpen
  exact ((e x).1 (h ⟨W, g.isOpen⟩ ⟨g, fun w hw y hy => (e y).2 ⟨hy.2, u w hw y hy.1 hy.2⟩, c⟩ hx)).2

theorem kills_far [Fintype ι] [Finite M] (t : IsTorsionKilledByPow p M) (V : GaloisSeq p) (v : ι → Place p) :
    ∃ N ≤ V.on, ∀ᶠ i in ApproximationUltrafilter p, ∀ f, Z1 (triv GQ M) (fld V.field.toSubgroup i) f →
      (∀ j ∈ Far fun k => (pl (v k) i).char, j ∈ fld V.field.toSubgroup i → f j = 0) → ∀ x ∈ fld N.toSubgroup i, f x = 0 := by
  classical
  obtain ⟨N, l, hN⟩ := kills_limit t (K := V.field) ((isPrimeSet_primesOf ⊤ ((Set.finite_range v).image _)).mono le_top)
  obtain ⟨V₁, l₁⟩ := exists_on_le N.toOpenSubgroup
  have l₂ : V₁.field.toSubgroup ≤ V.field.toSubgroup := fun _ h => l (l₁ h)
  refine ⟨V₁.on, l₂, ?_⟩
  let Good := fun m f => Z1 (triv GQ M) (V.U m) f ∧ ∀ j ∈ Far fun k => Quot.out (v k).char m, j ∈ V.U m → f j = 0
  have hc := eventually_all.2 fun k => eventually_char_pl_eq (v k)
  suffices key : ∀ F : ℕ → GQ → M, (∀ m, Good m (F m)) → ∀ᶠ m in NatHyperfilter, ∀ x ∈ V₁.U m, F m x = 0 by
    have : ∀ᶠ m in NatHyperfilter, ∀ f, Good m f → ∀ x ∈ V₁.U m, f x = 0 := los fun F =>
      (key (fun m => if Good m (F m) then F m else 0) fun m => by
        split_ifs with h
        exacts [h, ⟨.zero, fun _ _ _ => rfl⟩]).mono fun m h g => by rwa [if_pos g] at h
    filter_upwards [eventually_AF_snd this, ev_fld_field V, ev_fld_field V₁, hc] with i h e e₁ hc f z u x hx
    simp only [e, hc] at z u
    exact h f ⟨z, u⟩ x (e₁.le hx)
  intro F hF
  obtain ⟨V', h'⟩ := exists_seq_ker t V _ F (fun m => (hF m).1) fun m => (hF m).2
  obtain ⟨f, a⟩ := exists_approximatesOneCochain (U := fld V.field.toSubgroup) (F := fun i => F i.2) V'.on <| by
    filter_upwards [ev_fld_field V, ev_fld_field V'] with i e e'
    exact ⟨(hF _).1.1, fun a ha j hj => by rw [(hF _).1.2 a (e.le ha) j (e.le hj.1), h' _ j (e'.le hj.2), map_zero, add_zero]⟩
  have z : Z1 (triv _ M) V.field.toSubgroup f := (tr_z1 (sub_fld V.field) (IsContinuousCochain1.const _).app a).2 <|
    (ev_fld_field V).mono fun i e => by rw [e]; exact (hF _).1
  have u := (tr_all ((sub_out ⊤ v).inter V.field) (fun _ _ h => h.2) a (· = 0)).2 <| by
    filter_upwards [ev_fld_field V, hc] with i e hc j ⟨⟨_, u, hu, hj⟩, h⟩
    refine (hF _).2 j ⟨u, fun k hk => ?_, hj⟩ (e.le h)
    obtain ⟨g, hg⟩ := QPlace.exists_smul_eq ((hc k).trans hk.symm)
    exact hu k g ((fld_top i).ge trivial) hg
  have := (tr_all (sub_fld V₁.field) (fun i _ h => fld_mono l₂ i h) a (· = 0)).1 fun x hx =>
    hN f z (fun w hw y hy h => u y ⟨⟨trivial, w, fun k g _ e => hw ⟨_, ⟨k, rfl⟩, g, trivial, e⟩, hy⟩, h⟩) x (l₁ hx)
  by_contra hn
  obtain ⟨i, h1, h2, h3⟩ := (this.and ((ev_fld_field V₁).and (eventually_AF_snd (Ultrafilter.eventually_not.2 hn)))).exists
  exact h3 fun x hx => h1 x (h2.ge hx)

theorem bdd_global [Fintype ι] (K : LimitField p) (v : ι → Place p) :
    Bdd (fld K.toSubgroup) fun i => InertiaOutsidePlaces (fld K.toSubgroup i) fun k => pl (v k) i := fun M _ _ t => by
  refine frequently_atBot.2 fun N => ?_
  obtain ⟨V, l⟩ := exists_on_le (N.toOpenSubgroup ⊓ K)
  refine ⟨V.on, fun _ h => (l h).1, (kills_far t V v).imp fun N' h => ⟨h.1, h.2.mono fun i h f s z u n _ hn => ?_⟩⟩
  have le := fld_mono (K := V.field.toSubgroup) (L := K) (fun _ h => (l h).2) i
  exact h f ⟨s, fun a ha b hb => z a ⟨le ha, ha⟩ b ⟨le hb, hb⟩⟩ (fun j hj h => u j (far_out hj (le h)) ⟨le h, h⟩) n hn

theorem exists_reps_ext {K : LimitField p} {S T : Set (Place p)} {v : ι → Place p} (hS : IsStable K S) (hv : IsReps K S v)
    (hT : IsPrimeSet K T) (l : S ⊆ T) : ∃ (n : ℕ) (u : Fin n → Place p), IsReps K T (Sum.elim v u) ∧ ∀ k, u k ∉ S := by
  obtain ⟨n, u, hu⟩ := (hT.diff hS).exists_reps
  refine ⟨n, u, ⟨?_, fun w hw => ?_, ?_⟩, fun k => (hu.mem k).2⟩
  · rintro (k | k)
    exacts [l (hv.mem k), (hu.mem k).1]
  · by_cases h : w ∈ S
    exacts [(hv.surj w h).elim fun k h => ⟨.inl k, h⟩, (hu.surj w ⟨hw, h⟩).elim fun k h => ⟨.inr k, h⟩]
  · rintro (a | a) (b | b) g hg e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e
    · rw [hv.inj a b g hg e]
    · exact ((hu.mem b).2 (e ▸ hS g hg _ (hv.mem a))).elim
    · exact ((hu.mem a).2 ((hS.smul_mem_iff hg).1 (e ▸ hv.mem b))).elim
    · rw [hu.inj a b g hg e]

theorem exists_detect [Finite M] (t : IsTorsionKilledByPow p M) {K : LimitField p} {S : Set (Place p)} (hS : IsLevel K S) :
    ∃ T, IsLevel K T ∧ S ⊆ T ∧ ∀ {ι : Type} {v : ι → Place p}, IsReps K T v → ∀ f, Z1 (triv _ M) K.toSubgroup f →
      (∀ j ∈ Out K v, f j = 0) → (∀ k, v k ∉ S → OneCoboundary (triv _ M) ((v k).D ⊓ K) f) → OneCoboundary (triv _ M) K.toSubgroup f := by
  obtain ⟨N, l, hN⟩ := kills_limit t hS.toIsPrimeSet
  obtain ⟨r, rf, rK, re⟩ := exists_rep K.toSubgroup N
  choose q qo _ _ qS _ _ _ qN using fun b : 𝔾 p ⧸ N.toSubgroup =>
    chebotarev hS.toIsPrimeSet (rK b.out) (Set.countable_singleton N.toOpenSubgroup)
  have hT := hS.union (isPrimeSet_primesOf K ((Set.finite_range fun b => (q b).w).image _))
  refine ⟨_, hT, Set.subset_union_left, fun {ι v} hv f z u b => oneCoboundary_triv_iff.2 fun a ha => ?_⟩
  have key : ∀ w ∈ S ∪ primesOf K (Set.range fun b => (q b).w), w ∉ S → ∀ x ∈ w.D, x ∈ K → f x = 0 := fun w hw n x hx hK => by
    obtain ⟨k, g, hg, rfl⟩ := hv.surj w hw
    rw [← z.conj hg hK]
    exact oneCoboundary_triv_iff.1 (b k fun h => n (hS.stable g hg _ h)) _ ⟨Place.mem_D_smul.1 hx, K.mul_mem (K.mul_mem (K.inv_mem hg) hK) hg⟩
  have h0 := hN f z fun w hw x hx hK => by
    by_cases h : w ∈ S ∪ primesOf K (Set.range fun b => (q b).w)
    exacts [key w h hw x (w.I_le_D hx) hK, u x ((mem_out hT.stable hv).2 ⟨hK, w, h, hx⟩)]
  have h1 := key (q a).w (.inr ⟨_, ⟨_, rfl⟩, 1, one_mem _, one_smul _ _⟩) (by simpa using qS a 1) _ (qo a).isFrob.mem_D (qo a).isFrob.mem
  have h2 : a⁻¹ * (q a).φ ∈ N.toSubgroup := QuotientGroup.eq.1 <| by
    rw [← QuotientGroup.eq.2 (qN a _ rfl).2, rf.eq (Quotient.out_eq _), re a ha]
  simpa [h1, h0 _ h2] using (z.2 a ha _ (l h2)).symm

theorem ev_complex : ∀ᶠ N : LimitOpenNormalSubgroup p in atBot, TotallyComplex N.toSubgroup := by
  obtain ⟨N, h⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_ne (x := complexConjugation p)) fun h => by
    have := congrArg (fun g => (eps p g : ℤ_[p])) h
    norm_num [eps_complexConjugation] at this
  filter_upwards [eventually_le_atBot N] with V l g hg
  exact h (l (V.isNormal'.conj_mem _ hg g⁻¹)) (by group)

theorem ev_tw (t : IsTorsionKilledByPow p M) : ∀ᶠ N : LimitOpenNormalSubgroup p in atBot, Triv (tw (epsL p) M) N := (isContinuousCochain1_twist (p := p) (A := M)).ev.mono fun N h j hj m => by
  rw [← one_mul j, h 1 j hj]; simpa [tw] using pmul_one t m

theorem isMod_triv {G : Type} [Group G] [TopologicalSpace G] [Finite M] (t : IsTorsionKilledByPow p M) (H : Subgroup G) : IsMod (triv G M) H p :=
  ⟨‹_›, t, .const _, fun _ => rfl, fun _ _ _ _ _ => rfl⟩

attribute [local irreducible] ApproximationUltrafilter sec fld pl numberFieldLocalInvariant limitLocalInvariant

theorem ev_extend {M' A : Type} [AddCommGroup M'] [AddCommGroup A] {B : M →+ M' →+ A} {K : LimitField p}
    (hK : TotallyComplex K.toSubgroup) (d : IsDual (epsL p) K (triv _ M) (triv _ M') B) (w : Place p) :
    ∃ (ι : Type) (_ : Fintype ι) (v : ι → Place p), ∀ᶠ i in ApproximationUltrafilter p, ∀ f, Z1 (triv GQ M) ((pl w i).D ⊓ fld K i) f →
      ∃ h, Z1 (triv GQ M) (fld K.toSubgroup i) h ∧ (∀ j ∈ InertiaOutsidePlaces (fld K.toSubgroup i) fun k => pl (v k) i, h j = 0) ∧
        OneCoboundary (triv GQ M) ((pl w i).D ⊓ fld K i) (h - f) := by
  have := d.2.1
  obtain ⟨T, hT, l, det⟩ := exists_detect d.2.2 ((isLevel_pPlaces K.toSubgroup).union (w.isPrimeSet_prime K))
  obtain ⟨n, u, hu, -⟩ := exists_reps_ext (v := fun _ : Unit => w) (w.isPrimeSet_prime K).stable
    ⟨fun _ => w.mem_prime_self K, fun _ h => ⟨(), h⟩, fun _ _ _ _ _ => rfl⟩ hT.toIsPrimeSet fun _ h => l (.inr h)
  obtain ⟨ι, _, v, k₀, hv, e⟩ : ∃ (ι : Type) (_ : Fintype ι) (v : ι → Place p) (k : ι), IsReps K T v ∧ v k = w :=
    ⟨_, inferInstance, _, .inl (), hu, rfl⟩
  subst e
  have := Classical.decEq ι
  refine ⟨_, inferInstance, v, ?_⟩
  have r : ∀ {U : Idx p → Subgroup GQ}, ApproximatesOneCochain U (triv _ M') fun _ => triv GQ M' := (IsContinuousCochain1.const _).app
  obtain ⟨N, fin⟩ := (bdd_global K v).lev_z1 (sub_fld K) d.2 r
  have h0 : ∀ᶠ i in ApproximationUltrafilter p, ∀ h', Z1 (triv GQ M') (fld K.toSubgroup i) h' → (∀ j ∈ InertiaOutsidePlaces (fld K.toSubgroup i) fun k => pl (v k) i, h' j = 0) →
      (∀ k, k ≠ k₀ → OneCoboundary (triv GQ M') ((pl (v k) i).D ⊓ fld K i) h') → OneCoboundary (triv GQ M') (fld K.toSubgroup i) h' := by
    refine los fun F => Ultrafilter.eventually_imp.2 fun z => Ultrafilter.eventually_imp.2 fun j => Ultrafilter.eventually_imp.2 fun b => ?_
    obtain ⟨f, a⟩ := (bdd_global K v).up_z1 (sub_fld K) d.2 r z j
    refine (oneCoboundary_iff_eventually (sub_fld K) r a).1 (det hv f ((tr_z1 (sub_fld K) r a).2 z) ((tr_all (sub_out K v) (fun _ _ h => h.1) a (· = 0)).2 j)
      fun k hk => (oneCoboundary_iff_eventually (sub_loc K _) r a.inf).2 (b.mono fun i b => b k ?_))
    rintro rfl; exact hk (.inr (Place.mem_prime_self _ _))
  filter_upwards [fin, h0, ev_qLevel hK hT hv, ev_isDual (sub_fld K) (IsContinuousCochain1.const _).app r d] with i fin h0 q d f z
  have hx : ∀ k, Z1 (triv GQ M) ((pl (v k) i).D ⊓ fld K i) (if k = k₀ then f else 0) := fun k => by
    split_ifs with h
    · rw [h]; exact z
    · exact .zero
  obtain ⟨y, y1, y2, y3⟩ := relax (fun k => localDuality_numberField K.toSubgroup (v k) i) (fun _ => inf_le_right) d (approxOpenNormalSubgroup N i) fin {k | k ≠ k₀} _ hx
    fun h' a b c => Finset.sum_eq_zero fun k _ =>
      ((localDuality_numberField K.toSubgroup (v k) i).eq_zero d.tors ((hx k).cup (a.mono inf_le_right) (d.mono inf_le_right).equiv)).2 <|
        ((h0 h' a b c).mono inf_le_right).cup_right (hx k) (a.mono inf_le_right) (d.mono inf_le_right).equiv
  obtain ⟨h, a, b, c⟩ := ((sys p).glob q).one d (fun _ _ _ => rfl) y y1 y3
  have := c k₀
  rw [y2 k₀ fun h => h rfl, if_pos rfl] at this
  exact ⟨h, a, b, this⟩

theorem bdd_local (K : LimitField p) (w : Place p) : Bdd (fun i => (pl w i).D ⊓ fld K i) fun _ => ∅ := fun M _ _ t => by
  refine frequently_atBot.2 fun N => ?_
  have ⟨n, hn⟩ := t
  obtain ⟨N₀, h⟩ := eventually_atBot.1 ((eventually_le_atBot N).and ((ev_le K).and (ev_complex.and (ev_tw (IsTorsionKilledByPow.zmod (p := p) n)))))
  obtain ⟨V, l⟩ := exists_on_le N₀.toOpenSubgroup
  obtain ⟨l₁, l₂, tc, tr⟩ := h V.on l
  have : Finite (M →+ ZMod (p ^ n)) := DFunLike.finite _
  obtain ⟨ι, _, v, h⟩ := ev_extend (K := V.field) (B := (.eval : M →+ (M →+ ZMod (p ^ n)) →+ _)) tc
    ⟨isMod_triv t _, isMod_triv ((IsTorsionKilledByPow.zmod n).imp fun _ h f => AddMonoidHom.ext fun _ => h _) _, .zmod n, inferInstance,
      fun g hg _ _ => (tr g hg _).symm, eq_zero_of_hom hn, fun _ h => AddMonoidHom.ext h⟩ w
  refine ⟨V.on, l₁, (kills_far t V v).imp fun N' k => ⟨k.1, ?_⟩⟩
  filter_upwards [h, k.2] with i h k f s z _ x hx hN
  have le := fld_mono l₂ i
  obtain ⟨g, a, b, c⟩ := h f ⟨s, fun a ha b hb => z a ⟨⟨ha.1, le ha.2⟩, ha.2⟩ b ⟨⟨hb.1, le hb.2⟩, hb.2⟩⟩
  exact (sub_eq_zero.1 (oneCoboundary_triv_iff.1 c x ⟨hx.1.1, hx.2⟩)).symm.trans (k g a (fun j hj h => b j (far_out hj h)) x hN)

end ArtinSoluble.PoitouTate₃
