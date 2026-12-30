import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField.Transport
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.FunctionalEquation.TameInertiaGenerator
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.FixedFieldPlaces
open _root_.ArtinAllFields.Cx Function Filter
open ArtinSoluble hiding eps
open ArtinSoluble.C.Zeta (grp)
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} (S : F.Lev) {v : F.Prime}

theorem isFrob_frob (v : F.Prime) : v.place.IsFrob F.G (Gal.frob v) :=
  let ⟨φ, h⟩ := v.place.exists_isFrob F.K; Classical.epsilon_spec (p := fun g : F.G => v.place.IsFrob F.G g) ⟨⟨φ, h.1⟩, h⟩

theorem isTau_tau (n : ¬ Gal.Wild v) : v.place.IsTau F.G (Gal.tau v) := by
  refine (Classical.epsilon_spec (p := fun g : F.G => v.place.IsTau F.G g ∧ (v.place.I ≤ F.G → v.place.tame g = 1)) ?_).1
  by_cases l : v.place.I ≤ F.G
  · obtain ⟨t, h, e⟩ := Place.tame_surjOn n 1
    exact ⟨⟨t, l h⟩, ⟨⟨h, l h⟩, fun _ _ => e ▸ one_dvd _⟩, fun _ => e⟩
  · obtain ⟨t, h⟩ := Cheb.exists_isTau F.K v.place
    exact ⟨⟨t, h.1.2⟩, h, l.elim⟩

theorem kills_inertia {u τ} (np : Place.ofSeq p u ∉ pPlaces p) (h : (Place.ofSeq p u).IsTau F.G τ) {A : Type} [CommGroup A] [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] {n : ℕ} (o : ∀ a : A, a ^ p ^ n = 1) (f : S.H →* A) (c : Continuous f) (z : f (S.loc (.ofSeq p u) τ) = 1) {s : ℕ → GQ}
    (hs : ∀ m, s m ∈ (u m).I ⊓ grp (F.field m)) : f (S.loc (.ofSeq p u) (ofSeq p s)) = 1 := by
  obtain ⟨g, lg, e⟩ := StageFunctoriality.exists_extend (f.comp (S.locHom (.ofSeq p u)).toMonoidHom) (c.comp S.continuous_loc)
  obtain ⟨φ, l, k⟩ := Z.exists_locallyConstant_seq (L := F.K) (lg.comp_continuous continuous_subtype_val)
  have k (s : ℕ → GQ) (h : ∀ᶠ m in NatHyperfilter, s m ∈ (u m).D ⊓ grp (F.field m)) : ∀ᶠ m in NatHyperfilter, φ m (s m) = f (S.loc (.ofSeq p u) (ofSeq p s)) :=
    (k s (StageFunctoriality.mem_loc h).2).mono fun m k => k.trans (e ⟨_, StageFunctoriality.mem_loc h⟩)
  have mul : ∀ᶠ m in NatHyperfilter, ∀ a ∈ (u m).D ⊓ grp (F.field m), ∀ b ∈ (u m).D ⊓ grp (F.field m), φ m (a * b) = φ m a * φ m b := Z.los_eventually_forall fun a ha => Z.los_eventually_forall fun b hb => by
    filter_upwards [k a ha, k b hb, k (a * b) ((ha.and hb).mono fun _ h => mul_mem h.1 h.2)] with m h₁ h₂ h₃
    rw [h₁, h₂, ← map_mul, ← S.loc_mul (StageFunctoriality.mem_loc ha) (StageFunctoriality.mem_loc hb), ← map_mul]; exact h₃
  have ne := norm_ne_zero_iff.2 (h.tame_ne_zero (K := F.K) np)
  obtain ⟨t, ht, z, nm⟩ : ∃ t : ℕ → GQ, (∀ m, t m ∈ (u m).I ⊓ grp (F.field m)) ∧ g (ofSeq p t) = 1 ∧ ‖(Place.ofSeq p u).tame (ofSeq p t)‖ = ‖(Place.ofSeq p u).tame τ‖ :=
    by_contra fun n => limSub_subset (U := fun m => (u m).I ⊓ grp (F.field m))
      ((lg.isOpen_fiber 1).inter ((IsUltrametricDist.isOpen_sphere 0 ne).preimage (Place.ofSeq p u).continuous_tame)).isClosed_compl
      (fun s hs m => n ⟨s, hs, m.1, mem_sphere_zero_iff_norm.1 m.2⟩) (StageFunctoriality.limSub_inf ⟨(Place.I_ofSeq u).le h.1.1, h.1.2⟩)
      ⟨(e ⟨τ, Place.I_le_D _ h.1.1, h.1.2⟩).trans z, by simp⟩
  have dec {s : ℕ → GQ} (h : ∀ m, s m ∈ (u m).I ⊓ grp (F.field m)) : ∀ᶠ m in NatHyperfilter, s m ∈ (u m).D ⊓ grp (F.field m) :=
    .of_forall fun m => ⟨(u m).I_le_D (h m).1, (h m).2⟩
  have tau : (Place.ofSeq p u).IsTau F.K (ofSeq p t) := by
    refine ⟨⟨Z.ofSeq_mem_I (.of_forall fun m => (ht m).1), (StageFunctoriality.mem_loc (dec ht)).2⟩, fun σ k => .trans ?_ (h.2 σ k)⟩
    refine (ValuationRing.dvd_total _ _).elim id fun ⟨u, e⟩ => ?_
    rw [e, norm_mul, mul_eq_left₀ ne, ← PadicInt.isUnit_iff] at nm
    rw [e, nm.mul_right_dvd]
  by_contra ne
  obtain ⟨ψ, ne⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity A ℂ_[p] ne
  refine ne ((eventually_const (f := (NatHyperfilter : Filter ℕ))).1 ?_)
  filter_upwards [L.Fam.FamilyFunctionalEquation.generates np (StageFunctoriality.fieldSeq F) tau, Cheb.ae_char_ne (show (1 : 𝔾 p) • Place.ofSeq p u ∉ pPlaces p by rwa [one_smul]),
    mul, k s (dec hs), k t (dec ht)] with m gen ch mul a b
  have one : φ m 1 = 1 := by simpa using mul 1 (one_mem _) 1 (one_mem _)
  have b : φ m (t m) = 1 := b.trans ((e ⟨_, StageFunctoriality.mem_loc (dec ht)⟩).symm.trans z)
  rw [← a]
  exact Units.ext (gen ch (ht m) (fun x => (ψ (φ m x)).1) n ⟨((l m).comp fun a => (ψ a).1).continuous.continuousOn, by simp [one],
    fun a ha b hb => by simp [mul a ha b hb], by simp⟩ (fun g _ => by rw [← Units.val_pow_eq_pow_val, ← ψ.map_pow, o, ψ.map_one]; rfl) (by simp [b]) _ (hs m))

theorem recAt_mem (nw : ¬ Gal.Wild v) (U : OpenSubgroup S.H) (hU : S.loc v.place (Gal.tau v) ∈ U) {x : F.IdeleSequence} (hx : ∀ m, IsSUnit ∅ (x m)) : StageFunctoriality.recAt S v x ∈ U := by
  obtain ⟨g, hg, e⟩ := StageFunctoriality.exists_smul_seq v
  obtain ⟨n, o⟩ := IsFiniteZpModule.exists_pow_mem U
  have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  have := QuotientGroup.discreteTopology (N := U.toSubgroup) U.isOpen
  have t := isTau_tau nw
  refine (QuotientGroup.eq_one_iff _).1 (kills_inertia S (τ := g * Gal.tau v * g⁻¹) (n := n) (by rwa [← e, Place.smul_mem_pPlaces]) ?_
    (QuotientGroup.forall_mk.2 fun a => (QuotientGroup.eq_one_iff _).2 (o a)) (QuotientGroup.mk' U.toSubgroup) QuotientGroup.continuous_mk
    (by rw [← e, S.loc_smul hg]; exact (QuotientGroup.eq_one_iff _).2 hU) fun m => (StageFunctoriality.sym_symbol (v.seq m) (x m)).inertia.2 (hx m _ id))
  rw [← e]
  refine ⟨⟨Place.conj_mem_I_smul.2 t.1.1, (Place.Aux.conj_iff hg _).2 t.1.2⟩, (MulAut.conj g).surjective.forall.2 fun σ h => ?_⟩
  have i : σ ∈ v.place.I := Place.conj_mem_I_smul.1 h.1
  rw [MulAut.conj_apply, Place.tame_smul, Place.tame_conj _ _ (Cheb.eps_I nw i), Place.tame_conj _ _ (Cheb.eps_I nw t.1.1)]
  exact mul_dvd_mul_left _ (t.2 σ ⟨i, (Place.Aux.conj_iff hg _).1 h.2⟩)

theorem exists_ideles (nw : ¬ Gal.Wild v) (hv : v ∈ S.primes) : ∃ a b : F.IdeleSequence, (∀ᶠ m in NatHyperfilter, Gen.Valid p ⟨v.st m, a m, b m⟩) ∧
    S.localArtinSymbol a = S.loc v.place (Gal.frob v) ∧ S.localArtinSymbol b = S.loc v.place (Gal.tau v) := by
  obtain ⟨φ, h, e⟩ := S.exists_frobenius_localArtinSymbol_uniformiser v.place
  have i := h.isFrob_iff.1 (isFrob_frob v)
  obtain ⟨a, ua, ea⟩ := (S.image_inertia v.place).le ⟨_, i, rfl⟩
  obtain ⟨b, ub, eb⟩ := (S.image_inertia v.place).le ⟨_, (isTau_tau nw).1, rfl⟩
  simp only [Fld.prime_place] at e ea eb
  refine ⟨(fun m => unif (v.st m)) * fun m => part {v.st m} (a m), _, ?_, by
    rw [MonoidHom.map_mul, ← e, ea, ← S.loc_mul ⟨h.mem_D, h.1⟩ ⟨Place.I_le_D _ i.1, i.2⟩, mul_inv_cancel_left], eb⟩
  have gen : ∀ᶠ m in NatHyperfilter, ∀ x : GlobalReciprocity.SU (K := F.StageField m) ∅, ∃ (k : ℕ) (y : _), part {v.st m} x.1 = part {v.st m} (b m) ^ k * y ^ p := Fld.eventually_forall fun x => by
    obtain ⟨k, y, e⟩ : ∃ (k : ℕ) (y : S.H), S.loc v.place (Gal.tau v) ^ k * y ^ p = StageFunctoriality.recAt S v fun m => (x m).1 := by
      obtain ⟨_, ⟨k, rfl⟩, _, ⟨y, rfl⟩, e⟩ := Subgroup.mem_sup.1 (recAt_mem S nw ⟨_, Subgroup.isOpen_mono (le_sup_right (a := Subgroup.zpowers (S.loc v.place (Gal.tau v))))
        (IsFiniteZpModule.isOpen_range_pow S.H 1)⟩ (Subgroup.mem_sup_left (Subgroup.mem_zpowers _)) fun m => (x m).2)
      refine ⟨(k % p).toNat, S.loc v.place (Gal.tau v) ^ (k / p) * y, .trans ?_ e⟩
      rw [mul_pow, ← mul_assoc, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add, Int.toNat_of_nonneg (Int.emod_nonneg _ (NeZero.ne _)), Int.emod_add_ediv_mul]
      simp
    filter_upwards [(S.exists_pow_eq_localArtinSymbol_iff 1 ((fun m => part {v.st m} (x m).1) / (fun m => part {v.st m} (b m)) ^ k)).1 ⟨y, by
      rw [MonoidHom.map_div, MonoidHom.map_pow, eb, StageFunctoriality.localArtinSymbol_part_singleton S (.of_forall fun _ => rfl), ← e, pow_one, mul_div_cancel_left]⟩] with m ⟨y, e⟩
    have : S.st m ∩ {v.st m} = {v.st m} := Set.inter_eq_right.2 (Set.singleton_subset_iff.2 (.inl ⟨v, hv, rfl⟩))
    simp only [pow_one, Pi.div_apply, Pi.pow_apply, MonoidHom.map_div, MonoidHom.map_pow, part_part, this] at e
    exact ⟨k, y, by rw [e, mul_div_cancel]⟩
  filter_upwards [gen, v.st_spec] with m gen s
  exact ⟨mt s.1.1 nw, by simp only [Pi.mul_apply, unif, MonoidHom.map_mul, part_part, Set.inter_self], by
    simp only [Pi.mul_apply, mul_div_cancel_left]; exact GlobalReciprocity.part_mem _ (ua m), by simp only [part_part, Set.inter_self], GlobalReciprocity.part_mem _ (ub m), fun u h => gen ⟨u, h⟩⟩

variable (K : IntermediateField ℚ Qb) [NumberField K]

def lim₀ : (ℕ → (Af (FieldType₂ K))ˣ) →* S.H := S.localArtinSymbol.comp (MonoidHom.piMap (up F K))

theorem lim₀_eq {a : ℕ → (Af (FieldType₂ K))ˣ} {x : F.IdeleSequence} (h : ∀ᶠ m in NatHyperfilter, up F K m (a m) = x m) : lim₀ S K a = S.localArtinSymbol x := StageFunctoriality.localArtinSymbol_congr S h

variable (hK : F.K = .ofField p K)
include hK

theorem under_seq {P} (h : F.prime (.ofSeq p P) = v) : ∀ᶠ m in NatHyperfilter, FieldType₂.under K (v.seq m) = FieldType₂.under K (P m) := by
  filter_upwards [F.field_const hK, (Fld.prime_ofSeq v P).1 h] with m e h
  exact (same e).bij.1 (by rw [placeToStage_under e, placeToStage_under e, h]; rfl)

theorem exists_gen_ae (nw : ¬ Gal.Wild v) : ∃ a b : ℕ → (Af (FieldType₂ K))ˣ, (∀ᶠ m in NatHyperfilter, Gen.Valid p ⟨FieldType₂.under K (v.seq m), a m, b m⟩) ∧
    ∀ T : F.Lev, lim₀ T K a = T.loc v.place (Gal.frob v) ∧ lim₀ T K b = T.loc v.place (Gal.tau v) := by
  obtain ⟨S, hv⟩ : ∃ S : F.Lev, v ∈ S.primes := ⟨_, (Fld.Lev.mem_primes _).2 ((Gal.wildLev F).mem_add_self _)⟩
  obtain ⟨a, b, va, ea, eb⟩ := exists_ideles S nw hv
  have k (T : F.Lev) {x : F.IdeleSequence} {g : F.G} (e : S.localArtinSymbol x = S.loc v.place g) (h : ∀ᶠ m in NatHyperfilter, part {v.st m} (x m) = x m) :
      lim₀ T K (fun m => down F K m (x m)) = T.loc v.place g := by
    rw [← S.levelNormHom_loc T le_rfl (S.mem_primes.1 hv) g.2, ← e, S.map_localArtinSymbol_eq_part]
    apply lim₀_eq
    filter_upwards [F.field_const hK, h] with m e h
    rw [(same e).right, ← h, part_part, Set.inter_eq_right.2 (Set.singleton_subset_iff.2 (.inl ⟨v, hv, rfl⟩))]
  refine ⟨_, _, ?_, fun T => ⟨k T ea (va.mono fun _ h => h.ϖ_at), k T eb (va.mono fun _ h => h.τ_at)⟩⟩
  filter_upwards [F.field_const hK, va] with m e h
  exact (same e).valid (by rw [placeToStage_under e]; exact h)

theorem exists_num : ∃ D : Num F, D.fld = K := by
  choose! a b va lim using fun v : F.Prime => exists_gen_ae (v := v) K hK
  let G (v : F.Prime) (g : Gen (FieldType₂ K)) := (¬ Gal.Wild v → g.Valid p) ∧ ∀ P, F.prime (.ofQ p P) = v → g.w = FieldType₂.under K P
  have fix {P : Gen (FieldType₂ K) → Prop} {x : ℕ → Gen (FieldType₂ K)} (h : ∀ᶠ m in NatHyperfilter, P (x m)) : ∃ y : ℕ → Gen (FieldType₂ K), (∀ m, P (y m)) ∧ ∀ᶠ m in NatHyperfilter, y m = x m :=
    let ⟨n, k⟩ := h.exists; ⟨fun m => if P (x m) then x m else x n, fun m => by dsimp only; split_ifs <;> assumption, h.mono fun _ h => if_pos h⟩
  have good (v : F.Prime) : ∀ᶠ m in NatHyperfilter, G v ⟨FieldType₂.under K (v.seq m), a v m, b v m⟩ := by
    refine (eventually_imp_distrib_left.2 (va v)).and ?_
    by_cases h : ∃ P, F.prime (.ofQ p P) = v
    · obtain ⟨P, h⟩ := h
      filter_upwards [under_seq K hK h] with m e Q k
      obtain ⟨_, a, b⟩ := ((under_seq K hK h).and (under_seq K hK k)).exists
      exact e.trans (a.symm.trans b)
    · exact .of_forall fun m P k => (h ⟨P, k⟩).elim
  choose g gd eq using fun v => fix (P := G v) (good v)
  have ae := F.field_const hK
  obtain ⟨X, -, hX⟩ := exists_side ae.exists.choose_spec
  have c (S : F.Lev) {a b : ℕ → (Af (FieldType₂ K))ˣ} (h : ∀ᶠ m in NatHyperfilter, a m = b m) : lim₀ S K a = lim₀ S K b := StageFunctoriality.localArtinSymbol_congr S (h.mono fun m => congrArg (up F K m))
  refine ⟨⟨K, hK, X, hX, g, fun P => ?_, fun P m => (gd _ m).2 P rfl, fun v n m => (gd v m).1 n, (lim₀ · K), fun S x h => ?_, fun S P s x h => ?_,
    fun S v => (c S ((eq v).mono fun _ => congrArg Gen.ϖ)).trans (lim v v.2 S).1, fun S v => (c S ((eq v).mono fun _ => congrArg Gen.τ)).trans (lim v v.2 S).2⟩, rfl⟩
  · filter_upwards [eq (F.prime (.ofSeq p P)), under_seq K hK (P := P) rfl] with m a b
    rw [a, ← b]
  · rw [lim₀_eq S K (.of_forall fun _ => rfl), StageFunctoriality.localArtinSymbol_eq_prod]
    refine Finset.prod_eq_one fun v hv => ?_
    rw [← StageFunctoriality.localArtinSymbol_part_singleton S (.of_forall fun _ => rfl), ← S.localArtinSymbol.map_one]
    apply StageFunctoriality.localArtinSymbol_congr
    filter_upwards [ae, eq v, h v hv] with m e a h
    have := congrArg (up F K m) h
    rwa [a, (same e).map_part, Set.image_singleton, placeToStage_under e, MonoidHom.map_one] at this
  · rw [← StageFunctoriality.loc_eq S (.of_forall fun _ => StageFunctoriality.sym_symbol _ _) (ae.mono fun m e => sym_up e (h m)), ← S.localArtinSymbol_single]
    exact lim₀_eq S K (ae.mono fun m e => by rw [← placeToStage_under e, ← Set.image_singleton, ← (same e).map_part, (h m).1])

end ArtinAllFields.EF.Sh.FixedFieldPlaces
