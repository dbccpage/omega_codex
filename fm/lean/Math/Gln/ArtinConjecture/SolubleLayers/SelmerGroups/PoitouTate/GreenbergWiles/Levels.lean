import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.GreenbergWiles.CocycleCount
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.RelaxedConditions
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.LevelsWithRealPlaces
noncomputable section
namespace ArtinSoluble.PoitouTate₃.GreenbergWiles₃
open Function Filter
variable {p : ℕ} [hp : Fact p.Prime] {ι κ X M M' A : Type} [AddCommGroup M] [AddCommGroup M'] [AddCommGroup A]
  {ρ : GQ → M →+ M} {ρ' : GQ → M' →+ M'} {B : M →+ M' →+ A} {H U : Subgroup GQ} {J : Set GQ} {v : ι → QPlace} {n : ℕ}

def levelFilter (J : Set GQ) : Filter GQ := nhds 1 ⊔ 𝓟 J
def fil (H : Subgroup GQ) (J : Set GQ) : Filter H := (levelFilter J).comap Subtype.val
abbrev res (H : Subgroup GQ) (f : GQ → X) : H → X := fun g => f g
abbrev dec (U : Subgroup GQ) (v : ι → QPlace) (i : ι) : Subgroup U := (v i).D.subgroupOf U

theorem eventually_gfil_iff {P : GQ → Prop} : (∀ᶠ g in levelFilter J, P g) ↔ (∃ N : OpenNormalSubgroup GQ, ∀ g ∈ N, P g) ∧ ∀ g ∈ J, P g := by
  refine and_congr ⟨fun h => ?_, fun ⟨N, h⟩ => mem_of_superset N.toOpenSubgroup.mem_nhds_one h⟩ .rfl
  exact (ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 h)).imp
    fun N h => h.trans interior_subset

theorem ev_fil {P : H → Prop} :
    (∀ᶠ g in fil H J, P g) ↔ (∃ N : OpenNormalSubgroup GQ, ∀ g : H, g.1 ∈ N → P g) ∧ ∀ g : H, g.1 ∈ J → P g := by
  rw [fil, eventually_comap, eventually_gfil_iff]
  refine and_congr (exists_congr fun N => ?_) ?_ <;> exact ⟨fun h g hg => h _ hg g rfl, fun h _ hg g e => h g (e ▸ hg)⟩

theorem exists_ext {f : H → X} (h : ∀ᶠ j in fil H J, ∀ a, f (a * j) = f a) : ∃ F, IsContinuousCochain1 F ∧ res H F = f := by
  obtain ⟨⟨N, hN⟩, -⟩ := ev_fil.1 h
  obtain ⟨r, h1, h2, h3⟩ := exists_rep H N
  refine ⟨fun g => f ⟨r g, h2 g⟩, ⟨N, fun a j hj => by simp only [h1 a j hj]⟩, funext fun a => ?_⟩
  simpa using hN (a⁻¹ * ⟨r a, h2 a⟩) (QuotientGroup.eq.1 (h3 a a.2).symm) a

theorem exists_z1 {h} (hh : h ∈ Z (fil H J) (res H ρ)) : ∃ F, Z1 ρ H F ∧ (∀ j ∈ J, j ∈ H → F j = 0) ∧ res H F = h := by
  obtain ⟨F, s, rfl⟩ := exists_ext (f := h) (hh.2.mono fun j hj a => by simp [hh.1, hj])
  exact ⟨F, ⟨s, fun a ha b hb => hh.1 ⟨a, ha⟩ ⟨b, hb⟩⟩, fun j hj m => (ev_fil.1 hh.2).2 ⟨j, m⟩ hj, rfl⟩

theorem res_mem (one : ∀ m, ρ 1 m = m) {F} (z : Z1 ρ H F) (h : ∀ j ∈ J, F j = 0) : res H F ∈ Z (fil H J) (res H ρ) :=
  ⟨fun a b => z.cyc a a.2 b b.2, ev_fil.2 ⟨z.sm.imp fun N hN g hg => by
    rw [res, ← one_mul g.1, hN 1 g hg]; simpa [one] using z.cyc 1 H.one_mem 1 H.one_mem, fun g => h g⟩⟩

omit hp in
theorem mod_res (m : IsMod ρ H p) (t : Triv ρ J) (hn : ∀ x : M, n • x = 0) : Mod (fil H J) n (res H ρ) :=
  ⟨m.finite, hn, m.act.one, fun a b => m.act.mul a a.2 b b.2, ev_fil.2 ⟨m.sm.imp fun N hN g hg x => by
    rw [res, ← one_mul g.1, hN 1 g hg, m.act.one], fun g => t g⟩⟩

theorem mod_tw [Finite A] (t : IsTorsionKilledByPow p A) (hJ : ∀ j ∈ J, ratCyclotomicCharacter p j = 1) : Mod (levelFilter J) (Nat.card A) (tw (ratCyclotomicCharacter p) A) := by
  refine ⟨‹_›, fun _ => card_nsmul_eq_zero', fun m => by simpa [tw] using pmul_one t m, fun a b m => by simpa [tw] using pmul_mul t _ _ m,
    eventually_sup.2 ⟨?_, fun j hj m => by simpa [tw, hJ j hj] using pmul_one t m⟩⟩
  obtain ⟨k, hk⟩ := t
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (p ^ k)
  filter_upwards [(GQ.isLocallyConstant_apply z).eventually_eq 1] with g hg m
  exact (pmul_eq_of_cast hk (Cheb.toZModPow_padicCyclotomicCharacter (a := 1) hz (by simpa using hg)) m).trans (one_smul _ _)

theorem Mod.res (m : Mod (levelFilter J) n ρ) (H : Subgroup GQ) : Mod (fil H J) n (res H ρ) :=
  ⟨m.finite, m.tors, m.one, fun a b => m.mul a b, m.triv.comap _⟩

theorem triv_dual (d : IsDual (ratCyclotomicCharacter p) H ρ ρ' B) (t : Triv ρ J) (hJ : ∀ j ∈ J, j ∈ H ∧ ratCyclotomicCharacter p j = 1) : Triv ρ' J :=
  fun j hj y => sub_eq_zero.1 (d.sepRight _ fun x => by
    simpa [t j hj, tw, (hJ j hj).2, pmul_one d.tors, sub_eq_zero] using d.equiv j (hJ j hj).1 x y)

theorem dual_res (d : IsDual (ratCyclotomicCharacter p) H ρ ρ' B) (t : Triv ρ J) (hJ : ∀ j ∈ J, j ∈ H ∧ ratCyclotomicCharacter p j = 1) :
    Dual (fil H J) (res H (tw (ratCyclotomicCharacter p) A)) (res H ρ) (res H ρ') B :=
  ⟨mod_res d.left t fun x => d.sepLeft _ (by simp), mod_res d.right (triv_dual d t hJ) fun x => d.sepRight _ (by simp),
    fun g => d.equiv g g.2, d.sepLeft, d.sepRight⟩

theorem card_eq_pow [Finite A] (t : IsTorsionKilledByPow p A) : ∃ k, Nat.card A = p ^ k :=
  IsPGroup.exists_card_eq (p := p) (G := Multiplicative A) fun g => t.imp fun _ h => h g.toAdd

theorem Dual.exists_isDual [Finite A] [IsAddCyclic A] (t : IsTorsionKilledByPow p A) (hJ : J ⊆ H) {σ σ'}
    (d : Dual (fil H J) (res H (tw (ratCyclotomicCharacter p) A)) σ σ' B) : ∃ ρ ρ', IsDual (ratCyclotomicCharacter p) H ρ ρ' B ∧ Triv ρ J ∧ res H ρ = σ ∧ res H ρ' = σ' := by
  have ext {M : Type} [AddCommGroup M] {σ : H → M →+ M} (m : Mod (fil H J) (Nat.card A) σ) : ∃ ρ, IsMod ρ H p ∧ res H ρ = σ := by
    obtain ⟨ρ, s, rfl⟩ := exists_ext (f := σ) (m.triv.mono fun j h a => by ext; simp [m.mul, h])
    obtain ⟨k, hk⟩ := card_eq_pow t
    exact ⟨ρ, ⟨m.finite, ⟨k, hk ▸ m.tors⟩, s, m.one, fun a ha b hb => m.mul ⟨a, ha⟩ ⟨b, hb⟩⟩, rfl⟩
  obtain ⟨ρ, m, rfl⟩ := ext d.left
  obtain ⟨ρ', m', rfl⟩ := ext d.right
  exact ⟨ρ, ρ', ⟨m, m', t, ‹_›, fun g hg => d.equiv ⟨g, hg⟩, d.sepLeft, d.sepRight⟩,
    fun j hj => (ev_fil.1 d.left.triv).2 ⟨j, hJ hj⟩ hj, rfl, rfl⟩

theorem h0_dec (i : ι) : H0 (res U ρ) (dec U v i) = H0 ρ ((v i).D ⊓ U) :=
  Set.ext fun _ => ⟨fun h a ha => h ⟨a, ha.2⟩ ha.1, fun h a ha => h a ⟨ha, a.2⟩⟩

theorem out_eps (hv : ALevel p U v) : ∀ j ∈ InertiaOutsidePlaces U v, j ∈ U ∧ ratCyclotomicCharacter p j = 1 := fun _ ⟨h, w, hw, hI⟩ =>
  ⟨h, Cheb.padicCyclotomicCharacter_inertia (fun e => let ⟨i, g, hg, e⟩ := hv.over_p w e; hw i g hg e) hI⟩

theorem factor (f : U → X) (h : ∀ᶠ j in fil U (InertiaOutsidePlaces U v), ∀ a, f (a * j) = f a) : ∃ (Δ : Type) (_ : Group Δ) (_ : Finite Δ)
    (φ : U →* Δ) (F : Δ → X), Surjective φ ∧ (∀ᶠ j in fil U (InertiaOutsidePlaces U v), φ j = 1) ∧ ∀ a, F (φ a) = f a := by
  let S : Subgroup U := ⟨⟨⟨{j | ∀ a, f (a * j) = f a}, fun x y a => by rw [← mul_assoc, y, x]⟩, fun a => by rw [mul_one]⟩,
    fun {j} x a => by simpa using (x (a * j⁻¹)).symm⟩
  obtain ⟨⟨N, hN⟩, hJ⟩ := ev_fil.1 h
  have le : N.toSubgroup.subgroupOf U ≤ S.normalCore := Subgroup.normal_le_normalCore.2 hN
  have : N.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have := Subgroup.finiteIndex_of_le le
  refine ⟨U ⧸ S.normalCore, _, inferInstance, QuotientGroup.mk' _, fun x => f x.out, QuotientGroup.mk'_surjective _, ?_, fun a => ?_⟩
  · simp only [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    refine ev_fil.2 ⟨⟨N, le⟩, fun j ⟨_, w, hw, hI⟩ g => hJ _ ⟨SetLike.coe_mem _, g.1 • w, fun i u hu e => ?_, ?_⟩⟩
    · exact hw i _ (U.mul_mem (U.inv_mem g.2) hu) (by rw [mul_smul, e, inv_smul_smul])
    · simpa [QPlace.mem_I_smul, mul_assoc] using hI
  · obtain ⟨j, e⟩ := QuotientGroup.mk_out_eq_mul S.normalCore a
    exact (congrArg f e).trans (S.normalCore_le j.2 a)

theorem finite_Z [Finite ι] (hU : IsOpen (U : Set GQ)) {σ : U → M →+ M} (m : Mod (fil U (InertiaOutsidePlaces U v)) n σ) :
    Finite (Z (fil U (InertiaOutsidePlaces U v)) σ) := by
  have := m.finite
  obtain ⟨a, ha⟩ := QPlace.exists_ram_bound hU
  obtain ⟨b, hb⟩ := Finite.exists_le fun i => (v i).char
  obtain ⟨N, -, hN, le⟩ := GQ.hermite (.Iic (a + b)) (Nat.card M * U.index)
  have := N.quotient_finite_of_isOpen hN
  have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have key (h : Z (fil U (InertiaOutsidePlaces U v)) σ) (g : U) : h.1 (g : U ⧸ N.subgroupOf U).out = h.1 g := by
    let _ : MulAction U M := { smul g x := h.1 g + σ g x
                               one_smul x := show h.1 1 + σ 1 x = x by simpa [m.one] using h.2.1 1 1
                               mul_smul a b x := show h.1 _ + σ _ x = h.1 a + σ a (h.1 b + σ b x) by simp [h.2.1, m.mul, add_assoc] }
    let S := (MulAction.stabilizer U (0 : M)).map U.subtype
    have hS (g : U) : g.1 ∈ S ↔ h.1 g = 0 := (Subgroup.mem_map_iff_mem U.subtype_injective).trans (show h.1 g + σ g 0 = 0 ↔ _ by simp)
    obtain ⟨⟨N', hN'⟩, hJ⟩ := ev_fil.1 h.2.2
    have := le S (Subgroup.isOpen_mono (H₁ := N'.toSubgroup ⊓ U) (fun g hg => (hS ⟨g, hg.2⟩).2 (hN' _ hg.1)) (N'.isOpen.inter hU))
      (by rw [Subgroup.index_map_subtype, MulAction.index_stabilizer]; exact Nat.mul_le_mul_right _ (Set.ncard_le_card _))
      fun w hw g hg => by
        rw [Finset.mem_Iic] at hw
        have hgU := ha w (by omega) hg
        exact (hS ⟨g, hgU⟩).2 (hJ _ ⟨hgU, w, fun i u _ e => by have := hb i; rw [← e, QPlace.char_smul] at hw; omega, hg⟩)
    obtain ⟨j, e⟩ := QuotientGroup.mk_out_eq_mul (N.subgroupOf U) g
    rw [e, h.2.1, (hS j).1 (this j.2), map_zero, add_zero]
  exact .of_injective (fun h (x : U ⧸ N.subgroupOf U) => h.1 x.out) fun h k e =>
    Subtype.ext (funext fun g => by rw [← key h, ← key k]; exact congrFun e g)

omit hp in
theorem exists_enlarge (hv : ALevel p U v) (hn : ∀ i, (v i).char ≤ n) : ∃ (κ : Type) (_ : Fintype κ) (w : κ → QPlace),
    ALevel p U (Sum.elim v w) ∧ ∀ x : QPlace, x.char ≤ n ↔ ∃ i, ∃ g ∈ U, g • Sum.elim v w i = x := by
  let κ := {o : MulAction.orbitRel.Quotient U QPlace | o.out.char ≤ n ∧ ∀ i, ⟦v i⟧ ≠ o}
  have eq {x y : QPlace} {g} (hg : g ∈ U) (e : g • x = y) : (⟦y⟧ : MulAction.orbitRel.Quotient U QPlace) = ⟦x⟧ := Quotient.sound ⟨⟨g, hg⟩, e⟩
  have := U.quotient_finite_of_isOpen hv.isOpen
  have fin : κ.Finite := (Set.finite_range fun x : Set.Iic n × GQ ⧸ U => ⟦x.2.out⁻¹ • invFun QPlace.char x.1.1⟧).subset fun o ho => by
    obtain ⟨g, e⟩ := QPlace.exists_smul_eq (invFun_eq (f := QPlace.char) ⟨o.out, rfl⟩).symm
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U g
    exact ⟨(⟨_, ho.1⟩, g), (eq (U.inv_mem u.2) (by simp [hu, ← e, mul_smul])).trans o.out_eq⟩
  refine ⟨κ, fin.fintype, fun o => o.1.out, ⟨hv.isOpen, hv.complex, ?_, fun w hw => let ⟨i, h⟩ := hv.over_p w hw; ⟨.inl i, h⟩⟩,
    fun x => ⟨fun hx => ?_, ?_⟩⟩
  · rintro (i | i) (j | j) g hg e
    · exact congrArg _ (hv.inj i j g hg e)
    · exact (j.2.2 i ((eq hg e).symm.trans j.1.out_eq)).elim
    · exact (i.2.2 j ((eq hg e).trans i.1.out_eq)).elim
    · exact congrArg _ (Subtype.ext (i.1.out_eq.symm.trans ((eq hg e).symm.trans j.1.out_eq)))
  · by_cases! h : ∃ i, (⟦v i⟧ : MulAction.orbitRel.Quotient U QPlace) = ⟦x⟧
    · obtain ⟨i, h⟩ := h
      obtain ⟨g, e⟩ := Quotient.exact h.symm
      exact ⟨.inl i, g, g.2, e⟩
    · obtain ⟨g, e⟩ := Quotient.exact (Quotient.out_eq (⟦x⟧ : MulAction.orbitRel.Quotient U QPlace)).symm
      exact ⟨.inr ⟨⟦x⟧, ((QPlace.char_smul g.1 _).symm.trans (congrArg _ e)).trans_le hx, h⟩, g, g.2, e⟩
  · rintro ⟨i | i, g, -, rfl⟩ <;> rw [QPlace.char_smul]
    exacts [hn i, i.2.1]

theorem sum_deg [Fintype ι] (hv : ALevel p U v) : ∑ i, (if (v i).char = p then U.relIndex (v i).D else 0) = U.index := by
  have := U.quotient_finite_of_isOpen hv.isOpen
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨w, hw⟩ := QPlace.exists_char_eq hp.out
  rw [← Finset.sum_filter, Finset.sum_subtype (p := fun i => (v i).char = p) (F := inferInstance) _ (by simp)]
  choose g e using fun i : {i // (v i).char = p} => QPlace.exists_smul_eq (i.2.trans hw.symm)
  let F : (Σ i : {i // (v i).char = p}, (v i).D ⧸ U.subgroupOf _) → GQ ⧸ U := fun x => Quotient.map' (fun d : (v x.1).D => g x.1 * d)
    (fun a b => by simp [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf, mul_assoc]) x.2
  refine Nat.card_sigma.symm.trans (Nat.card_eq_of_bijective F ⟨?_, ?_⟩)
  · rintro ⟨i, ⟨a⟩⟩ ⟨j, ⟨b⟩⟩ hab
    have h1 : (g i * a)⁻¹ * (g j * b) ∈ U := QuotientGroup.eq.1 hab
    obtain rfl : j = i := Subtype.ext (hv.inj j i _ h1 (by
      rw [mul_smul, inv_smul_eq_iff, mul_smul, mul_smul, QPlace.mem_D.1 a.2, QPlace.mem_D.1 b.2, e, e]))
    exact congrArg (Sigma.mk j) ((QuotientGroup.eq (a := a) (b := b)).2 (by simpa [Subgroup.mem_subgroupOf, mul_assoc] using h1))
  · rintro ⟨k⟩
    obtain ⟨i, l, hl, el⟩ := hv.over_p (k⁻¹ • w) (by simpa)
    have hi : (v i).char = p := by simpa [hw] using congrArg QPlace.char el
    refine ⟨⟨⟨i, hi⟩, QuotientGroup.mk ⟨(g ⟨i, hi⟩)⁻¹ * k * l, ?_⟩⟩, (QuotientGroup.eq (b := k)).2 ?_⟩
    · rw [QPlace.mem_D, mul_smul, el, mul_smul, smul_inv_smul, inv_smul_eq_iff, e]
    · simpa [mul_assoc] using hl

end ArtinSoluble.PoitouTate₃.GreenbergWiles₃
