import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.GreenbergWiles.Levels
noncomputable section
namespace ArtinSoluble.PoitouTate₃.GreenbergWiles₃
open Function Filter
variable {p : ℕ} [hp : Fact p.Prime] {ι κ X M M' A : Type} [AddCommGroup M] [AddCommGroup M'] [AddCommGroup A]
  {ρ : GQ → M →+ M} {ρ' : GQ → M' →+ M'} {B : M →+ M' →+ A} {H U : Subgroup GQ} {J : Set GQ} {v : ι → QPlace} {n : ℕ}
  {inv : InvMap GQ} {w : QPlace}

variable (p) in
def LocalEuler : Prop := ∀ ⦃M M' A : Type⦄ [AddCommGroup M] [AddCommGroup M'] [AddCommGroup A] {ρ ρ'} {B : M →+ M' →+ A}
  {U : Subgroup GQ}, IsOpen (U : Set GQ) → ∀ v : QPlace, IsDual (ratCyclotomicCharacter p) (v.D ⊓ U) ρ ρ' B →
    numClasses ρ (v.D ⊓ U) {h | Z1 ρ (v.D ⊓ U) h} =
      Nat.card (H0 ρ (v.D ⊓ U)) * Nat.card (H0 ρ' (v.D ⊓ U)) * Nat.card M ^ (if v.char = p then U.relIndex v.D else 0)

theorem card_ker_pairing_mul_eq_card_ker_flip_mul [Finite M] [Finite M'] [Finite A] [IsAddCyclic A] (β : M →+ M' →+ A) :
    Nat.card β.ker * Nat.card M' = Nat.card β.flip.ker * Nat.card M := by
  have le {M M' : Type} [AddCommGroup M] [AddCommGroup M'] [Finite M'] (β : M →+ M' →+ A) : β.ker.index ≤ β.flip.ker.index := by
    have : Finite (M' ⧸ β.flip.ker →+ A) := DFunLike.finite _
    rw [AddSubgroup.index_ker]
    exact (Nat.card_le_card_of_injective (fun f : β.range => QuotientAddGroup.lift β.flip.ker f.1 fun y hy => by
      obtain ⟨_, x, rfl⟩ := f; exact DFunLike.congr_fun (AddMonoidHom.mem_ker.1 hy) x)
      fun f g e => Subtype.ext (AddMonoidHom.ext fun y => DFunLike.congr_fun e (QuotientAddGroup.mk y))).trans card_hom_le
  rw [← β.ker.card_mul_index, ← β.flip.ker.card_mul_index, (le β).antisymm (le β.flip)]; ring

abbrev Loc (H : Subgroup GQ) (ρ : GQ → M →+ M) : AddSubgroup (H → M) := Z (fil H ∅) (res H ρ)
def cob (H : Subgroup GQ) (ρ : GQ → M →+ M) : M →+ H → M := .mk' (fun m g => ρ g m - m) fun _ _ => by ext; simp; abel
def lz (w : QPlace) : (U → M) →+ ↥(w.D ⊓ U) → M := .mk' (fun h g => h ⟨g, g.2.2⟩) fun _ _ => rfl

theorem mem_cob {F} : res H F ∈ (cob H ρ).range ↔ OneCoboundary ρ H F :=
  exists_congr fun _ => ⟨fun h a ha => (congrFun h ⟨a, ha⟩).symm, fun h => funext fun a => (h a a.2).symm⟩
theorem lz_mem_range_cob_iff_oneCoboundary {h : U → M} {i} : lz (v i) h ∈ (cob _ ρ).range ↔ OneCoboundary (res U ρ) (dec U v i) h :=
  exists_congr fun _ => ⟨fun h a ha => (congrFun h ⟨a, ha, a.2⟩).symm, fun h => funext fun a => (h ⟨a, a.2.2⟩ a.2.1).symm⟩
theorem card_cob : Nat.card (cob H ρ).range * Nat.card (H0 ρ H) = Nat.card M := by
  rw [← (cob H ρ).ker.index_mul_card, AddSubgroup.index_ker]
  exact congrArg _ (Nat.card_congr (Equiv.subtypeEquivRight fun m => by simp [H0, cob, funext_iff, sub_eq_zero]))
theorem le_loc : Z (fil H J) (res H ρ) ≤ Loc H ρ := fun _ h => ⟨h.1, ev_fil.2 ⟨(ev_fil.1 h.2).1, nofun⟩⟩
theorem localization_mem_Loc {h} (hh : h ∈ Z (fil U J) (res U ρ)) : lz w h ∈ Loc (w.D ⊓ U) ρ :=
  ⟨fun a b => hh.1 ⟨a, a.2.2⟩ ⟨b, b.2.2⟩, ev_fil.2 ⟨(ev_fil.1 hh.2).1.imp fun _ h g => h ⟨g, g.2.2⟩, nofun⟩⟩

theorem numClasses_eq (m : IsMod ρ U p) (t : Triv ρ J) (hJ : J ⊆ U) (v : ι → QPlace) (S : Finset ι) :
    numClasses ρ U (SelmerCocycles₃ ρ U J (fun i => (v i).D ⊓ U) S) * Nat.card M =
      Nat.card {h // h ∈ Z (fil U J) (res U ρ) ∧ ∀ i ∈ S, lz (v i) h ∈ (cob _ ρ).range} * Nat.card (H0 ρ U) := by
  rw [numClasses_selmer_mul_card m t]
  refine congrArg (· * _) (Nat.card_congr (Equiv.subtypeEquivRight fun h => ⟨?_, fun ⟨h1, h2⟩ => ?_⟩))
  · rintro ⟨F, ⟨z, h1, h2⟩, rfl⟩; exact ⟨res_mem m.act.one z h1, fun i hi => mem_cob.2 (h2 i hi)⟩
  · obtain ⟨F, z, h, rfl⟩ := exists_z1 h1
    exact ⟨F, ⟨z, fun j hj => h j hj (hJ hj), fun i hi => mem_cob.1 (h2 i hi)⟩, rfl⟩

theorem numClasses_loc (m : IsMod ρ H p) : numClasses ρ H {h | Z1 ρ H h} * Nat.card M = Nat.card (Loc H ρ) * Nat.card (H0 ρ H) := by
  simpa [SelmerCocycles₃] using numClasses_eq (J := ∅) m nofun nofun Empty.elim ∅

theorem card_loc (E : LocalEuler p) (hU : IsOpen (U : Set GQ)) (d : IsDual (ratCyclotomicCharacter p) (w.D ⊓ U) ρ ρ' B) : Nat.card (Loc (w.D ⊓ U) ρ) =
    Nat.card M * Nat.card (H0 ρ' (w.D ⊓ U)) * Nat.card M ^ (if w.char = p then U.relIndex w.D else 0) := by
  have := d.left.finite
  refine Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := H0 ρ (w.D ⊓ U))) ?_
  rw [← numClasses_loc d.left, E hU w d]; ring

theorem finite_loc (E : LocalEuler p) (hU : IsOpen (U : Set GQ)) (d : IsDual (ratCyclotomicCharacter p) (w.D ⊓ U) ρ ρ' B) {L} (l : L ≤ Loc (w.D ⊓ U) ρ) :
    Finite L := by
  have := d.left.finite; have := d.right.finite
  have := Nat.finite_of_card_ne_zero ((card_loc E hU d).trans_ne (mul_pos (mul_pos Nat.card_pos Nat.card_pos) (pow_pos Nat.card_pos _)).ne')
  exact .of_injective _ (AddSubgroup.inclusion_injective l)

structure IsPair (inv : InvMap GQ) (B : M →+ M' →+ A) (β : Loc H ρ →+ Loc H ρ' →+ A) : Prop where
  eq : ∀ x y {F F'}, Z1 ρ H F → Z1 ρ' H F' → res H F = x.1 → res H F' = y.1 → β x y = inv A (cupOneOne B F F')
  left : ∀ x, (∀ y, β x y = 0) ↔ x.1 ∈ (cob H ρ).range
  right : ∀ y, (∀ x, β x y = 0) ↔ y.1 ∈ (cob H ρ').range

theorem exists_pair (l : LocalDuality (ratCyclotomicCharacter p) H inv) (d : IsDual (ratCyclotomicCharacter p) H ρ ρ' B) : ∃ β : Loc H ρ →+ Loc H ρ' →+ A, IsPair inv B β := by
  choose E z _ e using fun x : Loc H ρ => exists_z1 x.2
  choose E' z' _ e' using fun x : Loc H ρ' => exists_z1 x.2
  have c (x y) := (z x).cup (z' y) d.equiv
  have eq (x : Loc H ρ) (y : Loc H ρ') {F F'} (h : Z1 ρ H F) (h' : Z1 ρ' H F') (r : res H F = x.1) (r' : res H F' = y.1) :
      inv A (cupOneOne B (E x) (E' y)) = inv A (cupOneOne B F F') := l.toIsInv.congr d.tors (c x y) (h.cup h' d.equiv) fun a ha b hb =>
    show cupOneOne B (res H (E x)) (res H (E' y)) ⟨a, ha⟩ ⟨b, hb⟩ = cupOneOne B (res H F) (res H F') ⟨a, ha⟩ ⟨b, hb⟩ by rw [e, e', r, r']
  refine ⟨.mk' (fun x => .mk' (fun y => inv A (cupOneOne B (E x) (E' y))) fun a b => by
    rw [eq x (a + b) (z x) ((z' a).add (z' b)) (e x) (congrArg₂ (· + ·) (e' a) (e' b)), cup_add_right, l.toIsInv.add d.tors (c _ _) (c _ _)])
    fun a b => AddMonoidHom.ext fun y => (eq (a + b) y ((z a).add (z b)) (z' y) (congrArg₂ (· + ·) (e a) (e b)) (e' y)).trans (by
      rw [cup_add_left]; exact l.toIsInv.add d.tors (c _ _) (c _ _)), eq, fun x => ?_, fun y => ?_⟩
  · rw [← e x, mem_cob]
    exact ⟨fun h => l.one d (z x) fun F hF => (eq x ⟨_, res_mem d.right.act.one hF nofun⟩ (z x) hF (e x) rfl).symm.trans (h _),
      fun h y => (l.eq_zero d.tors (c x y)).2 (h.cup_left (z' y) d.equiv)⟩
  · rw [← e' y, mem_cob]
    refine ⟨fun h => l.one d.flip (z' y) fun F hF => (l.eq_zero d.tors ((z' y).cup hF d.flip.equiv)).2 ?_,
      fun h x => (l.eq_zero d.tors (c x y)).2 (h.cup_right (z x) (z' y) d.equiv)⟩
    simpa using (hF.cup_flip (z' y) d.equiv).sub ((l.eq_zero d.tors (hF.cup (z' y) d.equiv)).1
      ((eq ⟨_, res_mem d.left.act.one hF nofun⟩ y hF (z' y) rfl (e' y)).symm.trans (h _)))

structure Perp (β : Loc H ρ →+ Loc H ρ' →+ A) (L : AddSubgroup (H → M)) (L' : AddSubgroup (H → M')) : Prop where
  cob : ∀ m, cob H ρ m ∈ L
  le : L ≤ Loc H ρ
  iff : ∀ y : Loc H ρ', y.1 ∈ L' ↔ ∀ x : Loc H ρ, x.1 ∈ L → β x y = 0

theorem IsPair.relaxed {β : Loc H ρ →+ Loc H ρ' →+ A} (h : IsPair inv B β) (d : IsDual (ratCyclotomicCharacter p) H ρ ρ' B) : Perp β (Loc H ρ) (cob H ρ').range :=
  ⟨(dual_res (J := ∅) d nofun nofun).left.coboundary, le_rfl, fun y => (h.right y).symm.trans (by simp only [SetLike.coe_mem, true_imp_iff])⟩
theorem IsPair.strict {β : Loc H ρ →+ Loc H ρ' →+ A} (h : IsPair inv B β) (d : IsDual (ratCyclotomicCharacter p) H ρ ρ' B) : Perp β (cob H ρ).range ⊤ :=
  ⟨fun m => ⟨m, rfl⟩, fun _ ⟨m, e⟩ => e ▸ (h.relaxed d).cob m, fun y => iff_of_true trivial fun x hx => (h.left x).2 hx y⟩

theorem factor_cyclic (hU : IsOpen (U : Set GQ)) (hn : n ≠ 0) (t : ↥(w.D ⊓ U) → X) (h : ∀ᶠ j in fil (w.D ⊓ U) w.I, ∀ a, t (a * j) = t a) :
    ∃ (Δ : Type) (_ : Group Δ) (_ : Finite Δ) (_ : IsCyclic Δ) (π : ↥(w.D ⊓ U) →* Δ), n ∣ Nat.card Δ ∧ Surjective π ∧
      (∀ᶠ j in fil (w.D ⊓ U) w.I, π j = 1) ∧ ∀ a b, π a = π b → t a = t b := by
  obtain ⟨⟨N₀, hN₀⟩, hI⟩ := ev_fil.1 h
  have := U.quotient_finite_of_isOpen hU
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hr : (U.subgroupOf w.D).index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  obtain ⟨V, -, hV, hIV, dvd⟩ := Cheb.exists_unram_fixed w (mul_ne_zero hn hr)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (hU.inter (hV.inter N₀.isOpen)) ⟨U.one_mem, V.one_mem, N₀.one_mem⟩
  have : (w.I.subgroupOf w.D).Normal := ⟨fun _ hx g => QPlace.conj_mem_I g.2 hx⟩
  have : N.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let K := w.I.subgroupOf w.D ⊔ N.toSubgroup.subgroupOf w.D
  have : K.FiniteIndex := Subgroup.finiteIndex_of_le le_sup_right
  obtain ⟨φ, hφ⟩ := w.exists_isFrob
  lift φ to w.D using hφ.mem_D
  have : IsCyclic (w.D ⧸ K) := ⟨QuotientGroup.mk φ, fun g => QuotientGroup.induction_on g fun g => by
    obtain ⟨k, i, hi, e⟩ := hφ.generates (U := N.toSubgroup) N.isOpen g.2
    lift i to w.D using w.I_le_D hi
    exact ⟨k, (zpow_natCast _ k).trans ((QuotientGroup.mk_mul_of_mem (s := K) (φ ^ k) (b := i) (Subgroup.mem_sup_left hi)).symm.trans
      (QuotientGroup.eq.2 (Subgroup.mem_sup_right ((QuotientGroup.eq (s := N.toSubgroup) (a := φ.1 ^ k * i) (b := g)).1 e.symm))))⟩⟩
  let Δ := (U.subgroupOf w.D).map (QuotientGroup.mk' K)
  let π : ↥(w.D ⊓ U) →* Δ := .mk' (fun g => ⟨_, ⟨g, g.2.1⟩, g.2.2, rfl⟩) fun _ _ => rfl
  have hπ (g : ↥(w.D ⊓ U)) : π g = 1 ↔ ⟨g, g.2.1⟩ ∈ K := Subtype.ext_iff.trans (QuotientGroup.eq_one_iff _)
  refine ⟨Δ, _, inferInstance, inferInstance, π, ?_, fun ⟨_, g, hg, e⟩ => ⟨⟨g, g.2, hg⟩, Subtype.ext e⟩,
    ev_fil.2 ⟨⟨N, fun g hg => (hπ g).2 (Subgroup.mem_sup_right hg)⟩, fun g hg => (hπ g).2 (Subgroup.mem_sup_left hg)⟩, fun a b e => ?_⟩
  · have le : K ≤ V.subgroupOf w.D := sup_le (fun _ h => hIV h) fun _ h => (hN h).2.1
    exact (mul_dvd_mul_iff_right hr).1 ((dvd φ hφ K.index (le (K.pow_index_mem φ))).trans
      (Δ.card_mul_index.symm.dvd.trans (mul_dvd_mul_left _ (Subgroup.index_map_dvd _ (QuotientGroup.mk'_surjective K)))))
  obtain ⟨g, rfl⟩ := mul_left_surjective b a
  rw [map_mul, mul_eq_left, hπ] at e
  obtain ⟨i, hi, u, hu, e⟩ := Subgroup.mem_sup_of_normal_right.1 e
  have e : i.1 * u.1 = g.1 := congrArg Subtype.val e
  have uU : u.1 ∈ U := (hN hu).1
  have iU : i.1 ∈ U := (U.mul_mem_cancel_right uU).1 (e ▸ g.2.2)
  obtain rfl : (⟨i, i.2, iU⟩ * ⟨u, u.2, uU⟩ : ↥(w.D ⊓ U)) = g := Subtype.ext e
  exact (congrArg t (mul_assoc _ _ _).symm).trans ((hN₀ ⟨u, u.2, uU⟩ (hN hu).2.2 _).trans (hI ⟨i, i.2, iU⟩ hi _))

theorem exists_unram (hU : IsOpen (U : Set GQ)) {σ : ↥(w.D ⊓ U) → M →+ M} (m : Mod (fil (w.D ⊓ U) w.I) n σ) (t : ↥(w.D ⊓ U) → X)
    (h : ∀ᶠ j in fil (w.D ⊓ U) w.I, ∀ a, t (a * j) = t a) :
    ∃ φ, ∀ x, ∃ h ∈ Z (fil (w.D ⊓ U) w.I) σ, h φ = x ∧ ∀ g, ∃ k : ℕ, t (φ ^ k) = t g ∧ h (φ ^ k) = h g := by
  have := m.finite
  obtain ⟨Δ, _, _, _, π, dvd, s, h1, ht⟩ := factor_cyclic hU (Nat.card_pos (α := Equiv.Perm M)).ne' (fun g => (t g, σ g)) (by
    filter_upwards [h, m.triv] with j h h' a; ext <;> simp [h, h', m.mul])
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := Δ)
  obtain ⟨φ, rfl⟩ := s γ
  have hk (g : ↥(w.D ⊓ U)) : ∃ k : ℕ, π (φ ^ k) = π g := by simp only [map_pow]; exact mem_powers_iff_mem_zpowers.2 (hγ _)
  refine ⟨φ, fun x => ?_⟩
  obtain ⟨T, hT⟩ : ∃ T : Equiv.Perm M, ∀ y, T y = x + σ φ y :=
    ⟨⟨fun y => x + σ φ y, fun y => σ φ⁻¹ (y - x), fun y => by simp [← m.mul, m.one], fun y => by simp [← m.mul, m.one]⟩, fun _ => rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Δ →* Equiv.Perm M, ψ (π φ) = T := ⟨_, monoidHomOfForallMemZpowers_apply_gen hγ (by
    rw [orderOf_eq_card_of_forall_mem_zpowers hγ]; exact (orderOf_dvd_natCard T).trans dvd)⟩
  have aff (k : ℕ) (y : M) : (T ^ k) y = (T ^ k) 0 + σ (φ ^ k) y := by
    induction k with
    | zero => simp [m.one]
    | succ k ih => simp only [pow_succ', Equiv.Perm.mul_apply, ih, hT, m.mul, map_add, add_assoc]
  refine ⟨fun g => ψ (π g) 0, ⟨fun a b => ?_, h1.mono fun j h => by simp [h]⟩, by simp [hψ, hT],
    fun g => (hk g).imp fun k e => ⟨congrArg Prod.fst (ht _ _ e), by simp only [e]⟩⟩
  obtain ⟨k, e⟩ := hk a
  simp only [map_mul, ← e, ← (Prod.mk.inj (ht _ _ e)).2, map_pow, hψ]
  exact aff k _

theorem bd2_of_unram (hU : IsOpen (U : Set GQ)) (hw : w.char ≠ p) (d : IsDual (ratCyclotomicCharacter p) (w.D ⊓ U) ρ ρ' B)
    (m' : Mod (fil (w.D ⊓ U) w.I) n (res _ ρ')) {F F'} (z : res _ F ∈ Z (fil (w.D ⊓ U) w.I) (res _ ρ))
    (z' : res _ F' ∈ Z (fil (w.D ⊓ U) w.I) (res _ ρ')) : IsContinuousCoboundary2 (tw (ratCyclotomicCharacter p) A) (w.D ⊓ U) (cupOneOne B F F') := by
  have := d.finiteA
  have a := (mod_tw (J := w.I) d.tors fun j => Cheb.padicCyclotomicCharacter_inertia hw).res (w.D ⊓ U)
  have eqv : ∀ (g : ↥(w.D ⊓ U)) x y, B (res _ ρ g x) (res _ ρ' g y) = res _ (tw (ratCyclotomicCharacter p) A) g (B x y) := fun g => d.equiv g g.2
  suffices ∃ u, (∀ᶠ j in fil (w.D ⊓ U) w.I, ∀ a, u (a * j) = u a) ∧
      ∀ a b, cupOneOne B (res _ F) (res _ F') a b = d1 (res (w.D ⊓ U) (tw (ratCyclotomicCharacter p) A)) u a b by
    obtain ⟨u, h1, h2⟩ := this
    obtain ⟨u, s, rfl⟩ := exists_ext h1
    exact ⟨u, s, fun a ha b hb => h2 ⟨a, ha⟩ ⟨b, hb⟩⟩
  generalize res (w.D ⊓ U) F = f, res (w.D ⊓ U) F' = f', res (w.D ⊓ U) ρ = τ, res (w.D ⊓ U) ρ' = τ', res (w.D ⊓ U) (tw (ratCyclotomicCharacter p) A) = α at *
  obtain ⟨σ, hσ⟩ : ∃ σ : ↥(w.D ⊓ U) → A × M' →+ A × M', ∀ g x, σ g x = (α g x.1 - B (f g) (τ' g x.2), τ' g x.2) :=
    ⟨fun g => .mk' (fun x => (α g x.1 - B (f g) (τ' g x.2), τ' g x.2)) fun x y => by simp; abel, fun _ _ => rfl⟩
  have := m'.finite
  have f1 : f 1 = 0 := let ⟨N, h⟩ := (ev_fil.1 z.2).1; h 1 N.one_mem
  have m : Mod (fil (w.D ⊓ U) w.I) 0 σ := ⟨inferInstance, zero_nsmul, by simp [hσ, f1, a.one, m'.one],
    fun g h x => by simp [hσ, z.1 g h, a.mul, m'.mul, eqv]; abel, by filter_upwards [a.triv, m'.triv, z.2] with j h1 h2 h3; simp [hσ, h1, h2, h3]⟩
  obtain ⟨φ, H⟩ := exists_unram hU m f' (z'.2.mono fun j h a => by simp [z'.1 a j, h])
  obtain ⟨h, hh, hφ, hk⟩ := H (0, f' φ)
  have e (g : ↥(w.D ⊓ U)) : (h g).2 = f' g := by
    obtain ⟨k, e1, e2⟩ := hk g
    rw [← e1, ← e2]; clear e1 e2
    induction k with
    | zero => rw [pow_zero, show h 1 = 0 by simpa [m.one] using hh.1 1 1, eq_comm]; simpa [m'.one] using z'.1 1 1
    | succ k ih => rw [pow_succ, hh.1, z'.1, hσ, hφ, ← ih]; rfl
  refine ⟨fun g => (h g).1, hh.2.mono fun j hj a => by simp [hh.1 a j, hj], fun a b => ?_⟩
  simp [cupOneOne, d1, hh.1 a b, z'.1 a b, hσ, e]; abel

theorem IsPair.unram {β : Loc (w.D ⊓ U) ρ →+ Loc (w.D ⊓ U) ρ' →+ A} (h : IsPair inv B β) (l : IsInv (ratCyclotomicCharacter p) (w.D ⊓ U) inv)
    (E : LocalEuler p) (hU : IsOpen (U : Set GQ)) (hw : w.char ≠ p) (d : IsDual (ratCyclotomicCharacter p) (w.D ⊓ U) ρ ρ' B) (t : Triv ρ (w.I ∩ U)) :
    Perp β (Z (fil _ w.I) (res _ ρ)) (Z (fil _ w.I) (res _ ρ')) ∧ Nat.card (Z (fil (w.D ⊓ U) w.I) (res _ ρ)) = Nat.card M := by
  have du := dual_res d t fun j hj => ⟨⟨w.I_le_D hj.1, hj.2⟩, Cheb.padicCyclotomicCharacter_inertia hw hj.1⟩
  rw [show fil (w.D ⊓ U) (w.I ∩ U) = fil _ w.I from Filter.ext' fun P => by
    rw [ev_fil, ev_fil]; exact and_congr_right' (forall_congr' fun g => imp_congr_left (and_iff_left g.2.2))] at du
  have ge {M : Type} [AddCommGroup M] {σ : ↥(w.D ⊓ U) → M →+ M} (m : Mod (fil _ w.I) (Nat.card A) σ) (_ : Finite (Z (fil _ w.I) σ)) :
      Nat.card M ≤ Nat.card (Z (fil _ w.I) σ) :=
    let ⟨φ, H⟩ := exists_unram hU m (fun _ => ()) (by simp)
    Nat.card_le_card_of_surjective (·.1 φ) fun x => let ⟨h, hh, e, _⟩ := H x; ⟨⟨h, hh⟩, e⟩
  have f1 := finite_loc E hU d (le_loc (J := w.I)); have := finite_loc E hU d.flip le_rfl
  have := d.finiteA; have := d.cyclic; have := d.left.finite
  let γ := β.comp (AddSubgroup.inclusion (le_loc (J := w.I)))
  have sub {X : Type} [AddCommGroup X] {S T : AddSubgroup X} (l : S ≤ T) := Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe l).toEquiv
  have le : (Z (fil _ w.I) (res _ ρ')).addSubgroupOf (Loc _ ρ') ≤ γ.flip.ker := fun y hy => AddMonoidHom.ext fun x => by
    obtain ⟨F, z, -, e⟩ := exists_z1 x.2
    obtain ⟨F', z', -, e'⟩ := exists_z1 y.2
    exact (h.eq _ y z z' e e').trans ((l.eq_zero d.tors (z.cup z' d.equiv)).2 (bd2_of_unram hU hw d du.right (e ▸ x.2) (e' ▸ hy)))
  have k := card_ker_pairing_mul_eq_card_ker_flip_mul γ
  rw [show γ.ker = (cob _ ρ).range.addSubgroupOf _ from AddSubgroup.ext fun x => AddMonoidHom.ext_iff.trans (h.left _),
    sub (by rintro _ ⟨m, rfl⟩; exact du.left.coboundary m), card_loc E hU d.flip, if_neg hw, pow_zero, mul_one, mul_left_comm, card_cob, d.card_eq] at k
  have g1 := ge du.left f1
  have g2 := ge du.right (finite_loc E hU d.flip le_loc)
  rw [d.card_eq, ← sub le_loc] at g2
  obtain ⟨e1, e2⟩ := (mul_eq_mul_iff_eq_and_eq_of_pos (g2.trans (AddSubgroup.card_le_of_le le)) g1 Nat.card_pos Nat.card_pos).1 k
  exact ⟨⟨du.left.coboundary, le_loc, fun y => (SetLike.ext_iff.1 (AddSubgroup.eq_of_le_of_card_ge le (e1 ▸ g2)) y).trans
    (AddMonoidHom.ext_iff.trans ⟨fun h x hx => h ⟨x, hx⟩, fun h x => h _ x.2⟩)⟩, e2.symm⟩

end ArtinSoluble.PoitouTate₃.GreenbergWiles₃
