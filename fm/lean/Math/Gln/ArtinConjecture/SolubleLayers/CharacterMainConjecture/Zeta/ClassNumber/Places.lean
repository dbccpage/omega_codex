import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ClassNumber.Presentation
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ClassNumber.BlockDeterminant
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ClassNumber.Local
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.LimitFields.Sequences
noncomputable section
namespace ArtinSoluble.C.Zeta.TateFactorsClassNumber
open Z Filter Topology Function
open PadicHodge (Γ Qp)
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {B : Base p} {K : LimitField p} {T : Set (Place p)} {T' : ℕ → Set QPlace}
  {F : ℕ → IntermediateField ℚ Qb} [∀ m, NumberField (F m)] (hF : IsFieldSeq K.toSubgroup fun m => grp (F m))
variable {t : Typ B} {V I E : Type} [Fintype V] [Fintype I] [Fintype E] [DecidableEq E] {g : V → ℕ → GQ} {v : I → ℕ → QPlace}
open LimitFieldCharacters NumberField

theorem exists_zeta (k : Type) [Field k] [NumberField k] :
    ∃ ζ : kˣ, orderOf ζ = Units.torsionOrder k ∧ ∀ y : kˣ, IsOfFinOrder y → y ∈ Subgroup.zpowers ζ := by
  obtain ⟨z, hz⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Units.torsion k)
  have e : orderOf (Units.map (algebraMap (𝓞 k) k).toMonoidHom z.1) = Units.torsionOrder k := by
    rw [orderOf_injective _ (Units.map_injective RingOfIntegers.coe_injective)]; simp [hz, Units.torsionOrder]
  refine ⟨_, e, fun y hy => ?_⟩
  have : NeZero (orderOf y) := ⟨hy.orderOf_pos.ne'⟩
  rw [(IsPrimitiveRoot.iff_orderOf.2 e).zpowers_eq]
  exact orderOf_dvd_iff_pow_eq_one.1 (Units.dvd_torsionOrder_of_isPrimitiveRoot (IsPrimitiveRoot.coe_units_iff.2 (.orderOf y)))

theorem closure_basis {k : Type} [Field k] [NumberField k] {S : Set (Pl k)} {x : I → kˣ} (h : IsUnitBasis S x) {ζ : kˣ} (fin : IsOfFinOrder ζ)
    (gen : ∀ y : kˣ, IsOfFinOrder y → y ∈ Subgroup.zpowers ζ) : Subgroup.closure (.range fun i : Option I => i.elim ζ x) = UnitsAt Sᶜ := by
  have m (i : Option I) := Subgroup.subset_closure (Set.mem_range_self (f := fun i : Option I => i.elim ζ x) i)
  refine le_antisymm ((Subgroup.closure_le _).2 (Set.range_subset_iff.2 (Option.rec
    (fun v _ => (HeckeSeries₂.ord_eq_zero v ζ.ne_zero).1 ((ordMonoidHom₂ v).isOfFinOrder fin).eq_one') h.mem))) fun y hy => ?_
  obtain ⟨n, hn, -⟩ := h.basis y hy
  rw [← div_mul_cancel y (∏ i, x i ^ n i)]
  exact mul_mem (Subgroup.zpowers_le.2 (m none) (gen _ hn)) (prod_mem fun i _ => zpow_mem (m (some i)) _)

theorem exists_reps {X : Type} {Y : ℕ → Type} (P : X → Prop) (f : X → ∀ m, Y m) : ∃ (V : Type) (g : V → X), (∀ a, P (g a)) ∧
    (∀ a b, (∀ᶠ m in NatHyperfilter, f (g a) m = f (g b) m) → a = b) ∧ ∀ s, P s → ∃ a, ∀ᶠ m in NatHyperfilter, f s m = f (g a) m := by
  let R : Setoid {s // P s} := (NatHyperfilter.1.productSetoid Y).comap fun s => f s.1
  exact ⟨Quotient R, fun a => a.out.1, fun a => a.out.2, fun a b e => Quotient.out_equiv_out.1 e,
    fun s hs => ⟨⟦⟨s, hs⟩⟧, R.symm (Quotient.mk_out (s := R) ⟨s, hs⟩)⟩⟩

include hF

theorem exists_places (h : t.Good) (hK : ∀ g ∈ K, toAbsoluteGalois p g ∈ t.k) {d} {σ : ℕ → Fin d → GQ} (hσ : ∀ᶠ m in NatHyperfilter, t.IsEnum (grp (F m)) (σ m)) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (g : V → ℕ → GQ) (ε : Fin d ⊕ t.Off K ≃ Σ a, Γ p ⧸ CompletionGaloisGroup B K (g a)),
      (∀ i, cs B K (g (ε i).1) (ε i).2.out = i.elim (fun i => (ofSeq p (σ · i) : 𝔾 p ⧸ K.toSubgroup)) (·.1)) ∧
      ∀ᶠ m in NatHyperfilter, Injective (fun a => pl (F m) (wq B (g a) m)) ∧ .range (fun a => pl (F m) (wq B (g a) m)) = pl (F m) '' t.conn := by
  obtain ⟨V, g, mem, inj, onto⟩ : ∃ (V : Type) (g : V → ℕ → GQ), (∀ a, ∀ᶠ m in NatHyperfilter, wq B (g a) m ∈ t.conn) ∧
      (∀ a b, (∀ᶠ m in NatHyperfilter, pl (F m) (wq B (g a) m) = pl (F m) (wq B (g b) m)) → a = b) ∧
      ∀ s, (∀ᶠ m in NatHyperfilter, wq B s m ∈ t.conn) → ∃ a, ∀ᶠ m in NatHyperfilter, pl (F m) (wq B s m) = pl (F m) (wq B (g a) m) := by
    exact exists_reps (fun s => ∀ᶠ m in NatHyperfilter, wq B s m ∈ t.conn) fun s m => pl (F m) (wq B s m)
  have rep (c : 𝔾 p ⧸ K.toSubgroup) : ∃ s, c = ofSeq p s := c.inductionOn fun a => (K.exists_ofSeq a).imp fun _ => QuotientGroup.eq.2
  have inv (P : GQ → Prop) (hP : ∀ g, ∀ k ∈ t.k, P g → P (g * k)) s :
      P (toAbsoluteGalois p (ofSeq p s : 𝔾 p ⧸ K.toSubgroup).out) ↔ ∀ᶠ m in NatHyperfilter, P (s m) := by
    have := hK _ (QuotientGroup.eq.1 (QuotientGroup.out_eq' (ofSeq p s : 𝔾 p ⧸ K.toSubgroup)))
    rw [map_mul, map_inv, toAbsGaloisRat_ofSeq] at this
    refine (eventually_const (f := NatHyperfilter.1)).symm.trans (eventually_congr ?_)
    filter_upwards [((tendsto_ultralimit s).const_mul _).eventually_mem (t.k.isOpen.mem_nhds this)] with m k
    exact ⟨fun o => by simpa using hP _ _ k o, fun o => by simpa using hP _ _ (t.k.inv_mem k) o⟩
  have iΦ := inv (· ∈ t.Φ) fun g k o => (h.mul_mem g k o).2
  have ic := inv (B.inducedPlace · ∈ t.conn) fun g k o c => by simpa only [B.inducedPlace_mul] using conn_smul h _ (inv_mem o) _ c
  have cn : t.conn = B.inducedPlace '' t.Φ := B.placesOf_eq _
  let φ (i : Σ a, Γ p ⧸ CompletionGaloisGroup B K (g a)) := cs B K (g i.1) i.2.out
  let ψ : Fin d ⊕ t.Off K → 𝔾 p ⧸ K.toSubgroup := Sum.elim (fun i => ofSeq p (σ · i)) (·.1)
  have φi : Injective φ := by
    rintro ⟨a, x⟩ ⟨b, y⟩ e
    obtain ⟨s, hs⟩ := rep (φ ⟨b, y⟩)
    obtain rfl := inj a b ((((exists_cs hF).1 ⟨_, e.trans hs⟩).and ((exists_cs hF).1 ⟨_, hs⟩)).mono fun _ h => h.1.symm.trans h.2)
    simpa [φ, cs_eq] using e
  have σΦ i := (iΦ (σ · i)).2 (hσ.mono fun _ h => h.mem i)
  have ψi : Injective ψ := Injective.sumElim (fun i j e => by
    obtain ⟨m, a, b⟩ := (hσ.and ((coset_iff hF).1 e)).exists
    exact (a.bij _ (a.mem j)).unique b (by rw [inv_mul_cancel]; exact one_mem _)) Subtype.val_injective fun i o e => o.2.1 (e ▸ σΦ i)
  have φr c : c ∈ Set.range φ ↔ B.inducedPlace (toAbsoluteGalois p c.out) ∈ t.conn := by
    constructor
    · rintro ⟨⟨a, x⟩, rfl⟩
      simp only [φ, cs]
      rw [← ofSeq_loc tendsto_const_nhds, ← map_mul, ic]
      exact (mem a).mono fun m o => by rwa [Pi.mul_apply, (B.inducedPlace_eq_iff (g a m) _).2 ⟨_, rfl⟩]
    · obtain ⟨s, rfl⟩ := rep c
      intro o
      obtain ⟨a, e⟩ := onto s ((ic s).1 o)
      obtain ⟨x, e⟩ := (exists_cs hF).2 e
      exact ⟨⟨a, x⟩, (cs_eq.2 (QuotientGroup.out_eq' _)).trans e⟩
  have R : Set.range ψ = .range φ := by
    ext c; rw [φr]; constructor
    · rintro ⟨i | o, rfl⟩; exacts [cn.ge ⟨_, σΦ i, rfl⟩, o.2.2]
    intro o
    by_cases k : toAbsoluteGalois p c.out ∈ t.Φ
    · obtain ⟨s, rfl⟩ := rep c
      obtain ⟨i, e⟩ := Ultrafilter.eventually_exists_iff.1 ((hσ.and ((iΦ s).1 k)).mono fun m h => (h.1.bij _ h.2).exists)
      exact ⟨.inl i, (coset_iff hF).2 e⟩
    · exact ⟨.inr ⟨c, k, o⟩, rfl⟩
  have : Finite V := .of_injective (fun a => φ ⟨a, default⟩) fun a b e => congrArg Sigma.fst (φi e)
  obtain ⟨s, hs⟩ : ∃ s, s ∈ t.Φ := (_root_.em (1 ∈ t.Φ)).elim (⟨_, ·⟩) fun o => ⟨_, (h.conj_mem 1).2 o⟩
  refine ⟨V, .ofFinite V, (onto (fun _ => s) (.of_forall fun _ => cn.ge ⟨s, hs, rfl⟩)).nonempty, g,
    ((Equiv.ofInjective ψ ψi).trans (Set.equivOfEq R)).trans (Equiv.ofInjective φ φi).symm, fun i => Equiv.apply_ofInjective_symm φi _,
    .and (eventually_all.2 fun a => eventually_all.2 fun b => los_eventually_imp fun e => .of_forall fun _ => inj a b e) ?_⟩
  have : ∀ᶠ m in NatHyperfilter, ∀ s, B.inducedPlace s ∈ t.conn → ∃ a, pl (F m) (wq B (g a) m) = pl (F m) (B.inducedPlace s) :=
    los_eventually_forall fun s hs => (onto s hs).elim fun a e => e.mono fun _ e => ⟨a, e.symm⟩
  filter_upwards [this, eventually_all.2 mem] with m o mem
  refine (Set.range_subset_iff.2 fun a => Set.mem_image_of_mem _ (mem a)).antisymm (Set.image_subset_iff.2 fun w hw => ?_)
  obtain ⟨s, -, rfl⟩ := cn.le hw
  exact o s hw

theorem eventually_pls_injective_and_range_eq (h : t.Good) (hT : IsLevel K T) (hT' : IsSetSeq T T') (hv : t.IsEtale K T fun i => Place.ofSeq p (v i))
    (hg : ∀ᶠ m in NatHyperfilter, Injective (fun a => pl (F m) (wq B (g a) m)) ∧ .range (fun a => pl (F m) (wq B (g a) m)) = pl (F m) '' t.conn)
    (le : ∀ᶠ m in NatHyperfilter, grp (F m) ≤ t.k) : ∀ᶠ m in NatHyperfilter, Injective (auxiliaryObject₂ B F g v m) ∧ .range (auxiliaryObject₂ B F g v m) = pl (F m) '' T' m := by
  have D w : Place.ofSeq p w ∈ T \ above p t.conn ↔ ∀ᶠ m in NatHyperfilter, w m ∈ T' m ∧ w m ∉ t.conn :=
    ((hT' w).and ((setSeq_conn h).not_mem w)).trans eventually_and.symm
  have P i w : Place.ofSeq p w ∈ (Place.ofSeq p (v i)).prime K ↔ ∀ᶠ m in NatHyperfilter, pl (F m) (v i m) = pl (F m) (w m) := by
    simp only [place_eq_iff_exists_smul]; exact hF.prime _ _
  have a : ∀ᶠ m in NatHyperfilter, ∀ w, w ∈ T' m ∧ w ∉ t.conn → ∃ i, pl (F m) (v i m) = pl (F m) w :=
    los_eventually_forall fun w o => (hv.bij _ ((D w).2 o)).exists.elim fun i e => ((P i w).1 e).mono fun _ e => ⟨i, e⟩
  have b : ∀ᶠ m in NatHyperfilter, ∀ i j, pl (F m) (v i m) = pl (F m) (v j m) → i = j := eventually_all.2 fun i => eventually_all.2 fun j =>
    los_eventually_imp fun e => .of_forall fun _ => (hv.bij _ (hv.mem j)).unique ((P i _).2 e) (Place.mem_prime_self ..)
  have c : ∀ᶠ m in NatHyperfilter, ∀ w ∈ t.conn, w ∈ T' m := los_eventually_forall fun w o => (hT' w).1 (hT.pPlaces_subset
    ((Place.char_ofSeq w).trans (Germ.coe_eq.2 (o.mono fun _ => char_of_mem_placesOf))))
  filter_upwards [a, b, c, eventually_all.2 fun i => (D _).1 (hv.mem i), hg, le] with m a b c d hg le
  rw [show auxiliaryObject₂ B F g v m = Sum.elim (fun a => pl (F m) (wq B (g a) m)) fun i => pl (F m) (v i m) by funext i; cases i <;> rfl,
    Set.Sum.elim_range, hg.2]
  refine ⟨hg.1.sumElim b fun x i e => ?_, (Set.union_subset (Set.image_mono c) (Set.range_subset_iff.2 fun i =>
    Set.mem_image_of_mem _ (d i).1)).antisymm (Set.image_subset_iff.2 fun w o =>
      (_root_.em (w ∈ t.conn)).imp (Set.mem_image_of_mem _) fun k => a w ⟨o, k⟩)⟩
  obtain ⟨w, o, e⟩ := hg.2.le ⟨x, e⟩
  obtain ⟨k, hk, e⟩ := (place_eq_iff_exists_smul _).1 e
  exact (d i).2 (e ▸ conn_smul h k (le hk) w o)

theorem exists_global (ε : E ≃ Σ a, Γ p ⧸ CompletionGaloisGroup B K (g a))
    (hg : ∀ᶠ m in NatHyperfilter, Injective (fun a => pl (F m) (wq B (g a) m)) ∧ .range (fun a => pl (F m) (wq B (g a) m)) = pl (F m) '' t.conn) :
    ∃ (μ : Type) (_ : CommGroup μ) (_ : Fintype μ) (e : μ × Multiplicative (E → ℤ_[p]) ≃* LocalUnitsProduct B K g) (M : Matrix E E (Qp p)),
      (∀ z s, P.padicLogarithm ((ε s).2.out (e z (ε s).1).1.1) = ∑ a, z.2.toAdd a • M a s) ∧
      ∀ᶠ m in NatHyperfilter, ‖M.det‖ * ‖B.ι (vol (pl (F m) '' t.conn))‖ = ‖(Nat.card μ : ℂ_[p])‖ := by
  classical
  choose c hc using fun a => exists_coords B (H := CompletionGaloisGroup B K (g a)) isOpen_localSubgroup
  let e : (∀ a, (c a).μ) × Multiplicative (E → ℤ_[p]) ≃* ∀ a, (c a).μ × Multiplicative (Γ p ⧸ CompletionGaloisGroup B K (g a) → ℤ_[p]) :=
    ⟨⟨fun z a => (z.1 a, .ofAdd fun s => z.2.toAdd (ε.symm ⟨a, s⟩)),
      fun z => (fun a => (z a).1, .ofAdd ((Sigma.uncurry fun a => (z a).2.toAdd) ∘ ε)),
      fun z => by ext <;> simp [Sigma.uncurry], fun z => by simp; rfl⟩, fun _ _ => rfl⟩
  refine ⟨_, inferInstance, .ofFinite _, e.trans (.piCongrRight fun a => (c a).e), (Matrix.blockDiagonal' fun a => (c a).M).submatrix ε ε,
    fun z s => ?_, ?_⟩
  · rw [← ε.symm.sum_comp]
    simp only [Matrix.submatrix_apply, ε.apply_symm_apply]
    obtain ⟨a, s⟩ := ε s
    rw [Fintype.sum_sigma, Fintype.sum_eq_single a fun b o => by simp [Matrix.blockDiagonal'_apply_ne _ _ _ o]]
    simp only [Matrix.blockDiagonal'_apply_eq]
    exact (c a).log (e z a) s
  · filter_upwards [hg, eventually_all.2 fun a => locGrp_eq B hF (g a)] with m hg k
    rw [Matrix.det_submatrix_equiv_self, det_blocks, ← hg.2, vol, finprod_mem_range hg.1, finprod_eq_prod_of_fintype, Nat.card_pi]
    simp only [Complex.ofReal_prod, map_prod, Nat.cast_prod, norm_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ => by rw [← hc a _ _ (k a), vol, finprod_mem_singleton]

theorem exists_lm_zeta [Nonempty V] {μ : Type} [CommGroup μ] [Finite μ] (e : μ × Multiplicative (E → ℤ_[p]) ≃* LocalUnitsProduct B K g)
    {ζ : ∀ m, (F m)ˣ} (fin : ∀ m, IsOfFinOrder (ζ m)) : ∃ z, lm B K g ζ = e (z, 1) ∧ ∀ᶠ m in NatHyperfilter, orderOf z = orderOf (ζ m) := by
  have : ∀ᶠ m in NatHyperfilter, ∃ z, (∀ a, (e (z, 1) a).1.1 = em B (F m) (g a m) (ζ m)) ∧ orderOf z = orderOf (ζ m) := by
    filter_upwards [eventually_all.2 fun a => locGrp_eq B hF (g a)] with m k
    choose u hu using fun a => exists_unit (k a) (x := ζ m) (((em B (F m) (g a m)).toMonoidHom.comp (Units.coeHom _)).isOfFinOrder (fin m)).norm_eq_one
    have o : orderOf u = orderOf (ζ m) := orderOf_eq_orderOf_iff.2 fun n => by
      have k a : (u ^ n) a = 1 ↔ ζ m ^ n = 1 := by
        rw [Subtype.ext_iff, Units.ext_iff, Units.ext_iff, ← (em B (F m) (g a m)).injective.eq_iff]; simp [hu]
      exact funext_iff.trans ((forall_congr' k).trans (forall_const _))
    obtain ⟨⟨z, c⟩, rfl⟩ := e.surjective u
    rw [e.orderOf_eq] at o
    obtain rfl : c = 1 := (orderOf_pos_iff.1 ((fin m).orderOf_pos.trans_eq o.symm)).snd.eq_one'
    exact ⟨z, hu, by simpa [Prod.orderOf] using o⟩
  obtain ⟨z, h⟩ := Ultrafilter.eventually_exists_iff.1 this
  refine ⟨z, funext fun a => ?_, h.mono fun _ h => h.2⟩
  have : TendsToLocalUnit ζ (e (z, 1) a) := tendsto_nhds_of_eventually_eq (h.mono fun _ h => (h.1 a).symm)
  exact Subtype.ext (Units.ext (tendsto_nhds_unique (Classical.epsilon_spec (p := TendsToLocalUnit ζ) ⟨_, this⟩) this))

theorem artinSymbol_pow_eq_one {A : Type} [CommGroup A] [Finite A] [TopologicalSpace A] [DiscreteTopology A] {w} (l : DD K w →ₜ* A) {ζ : ∀ m, (F m)ˣ} {n}
    (h : ∀ᶠ m in NatHyperfilter, n = orderOf (ζ m)) : l (sy hF w ζ) ^ n = 1 := by
  obtain ⟨r, -, e⟩ := loc_seq hF l
  obtain ⟨m, rfl, e⟩ := (h.and (e ζ)).exists
  rw [← e, ← map_pow, pow_orderOf_eq_one, map_one]

theorem dir_zeta (l : Dir p (Cl K.toSubgroup T)) (w) {ζ : ∀ m, (F m)ˣ} {n} (n0 : 0 < n) (h : ∀ᶠ m in NatHyperfilter, n = orderOf (ζ m)) :
    l (toCl _ T (up (sy hF w ζ))) = 1 := by
  refine (l.toMonoidHom.isOfFinOrder (isOfFinOrder_iff_pow_eq_one.2 ⟨n, n0, by_contra fun o => ?_⟩)).eq_one'
  obtain ⟨U, k, -⟩ := Cl.residually_p _ _ _ o
  have : DiscreteTopology (_ ⧸ U.toSubgroup) := QuotientGroup.discreteTopology U.isOpen
  exact k ((QuotientGroup.eq_one_iff (N := U.toSubgroup) _).1
    (artinSymbol_pow_eq_one (A := _ ⧸ U.toSubgroup) hF (.comp ⟨QuotientGroup.mk' U.toSubgroup, QuotientGroup.continuous_mk⟩ ((toCl _ T).comp (up (w := w)))) h))

end ArtinSoluble.C.Zeta.TateFactorsClassNumber
