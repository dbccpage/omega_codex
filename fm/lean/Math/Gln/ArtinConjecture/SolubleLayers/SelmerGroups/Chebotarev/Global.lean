import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.LocalGroups
noncomputable section
namespace ArtinSoluble.Cheb
open Filter Topology
variable {p : ℕ} {K : LimitField p} {S : Set (Place p)} {w : Place p} {g : 𝔾 p}

theorem los {α : Type*} [Nonempty α] {P : ℕ → α → Prop} (h : ∀ s : ℕ → α, ∀ᶠ m in NatHyperfilter, P m (s m)) :
    ∀ᶠ m in NatHyperfilter, ∀ x, P m x :=
  (h fun m => Classical.epsilon fun x => ¬ P m x).mono fun m hm x =>
    by_contra fun hx => Classical.epsilon_spec (p := fun x => ¬ P m x) ⟨x, hx⟩ hm

theorem exists_seq (K : LimitField p) : ∃ V : ℕ → Subgroup GQ,
    (∀ s, ofSeq p s ∈ K ↔ ∀ᶠ m in NatHyperfilter, s m ∈ V m) ∧
    ∀ᶠ m in NatHyperfilter, IsOpen (V m : Set GQ) ∧ (V m).index ≤ K.toSubgroup.index := by
  obtain ⟨M, hM⟩ := exists_le K
  have reps : ∀ L : LimitField p, ∃ r : 𝔾 p ⧸ L.toSubgroup → ℕ → GQ, ∀ s, ∃ q, ofSeq p ((r q)⁻¹ * s) ∈ L :=
    fun L => by
      choose r hr using fun q : 𝔾 p ⧸ L.toSubgroup => approx q.out L
      refine ⟨r, fun s => ⟨ofSeq p s, ?_⟩⟩
      rw [map_mul, map_inv]
      exact (QuotientGroup.eq (s := L.toSubgroup)).1 ((QuotientGroup.eq.2 (hr _)).trans (QuotientGroup.out_eq' _))
  obtain ⟨A, hA⟩ : ∃ A : ℕ → Set GQ, ∀ s, ofSeq p s ∈ K ↔ ∀ᶠ m in NatHyperfilter, s m ∈ A m := by
    obtain ⟨r, hr⟩ := reps M.field
    refine ⟨fun m => {x | ∃ q, ofSeq p (r q) ∈ K ∧ (r q m)⁻¹ * x ∈ M.U m}, fun s => ⟨fun h => ?_, fun h => ?_⟩⟩
    · obtain ⟨q, hq⟩ := hr s
      exact ((M.ofSeq_mem_field _).1 hq).mono fun m hm => ⟨q, (mem_iff_of_near (by simpa using hM hq)).2 h, hm⟩
    · obtain ⟨q, hq⟩ := Ultrafilter.eventually_exists_iff.1 h
      exact (mem_iff_of_near (by simpa using hM ((M.ofSeq_mem_field ((r q)⁻¹ * s)).2 (hq.mono fun _ h => h.2)))).1
        hq.exists.choose_spec.1
  have h1 : ∀ᶠ m in NatHyperfilter, ∀ x, x ∈ M.U m → x ∈ A m :=
    los fun s => Ultrafilter.eventually_imp.2 fun h => (hA s).1 (hM ((M.ofSeq_mem_field s).2 h))
  have h2 : ∀ᶠ m in NatHyperfilter, ∀ x, x ∈ A m → ∀ y, y ∈ A m → x * y⁻¹ ∈ A m :=
    los fun s => Ultrafilter.eventually_imp.2 fun hs => los fun t => Ultrafilter.eventually_imp.2 fun ht =>
      (hA (s * t⁻¹)).1 (by simpa using mul_mem ((hA s).2 hs) (inv_mem ((hA t).2 ht)))
  obtain ⟨V, hV⟩ := Filter.Eventually.choice (r := fun m (V : Subgroup GQ) => ∀ x, x ∈ A m ↔ x ∈ V)
    ((h1.and h2).mono fun m hm => ⟨Subgroup.ofDiv (A m) ⟨1, hm.1 1 (one_mem _)⟩ hm.2, fun _ => Iff.rfl⟩)
  have hK := fun s => (hA s).trans (eventually_congr (hV.mono fun m hm => hm (s m)))
  obtain ⟨r, hr⟩ := reps K
  have h3 : ∀ᶠ m in NatHyperfilter, ∀ x, ∃ q, (r q m)⁻¹ * x ∈ V m :=
    los fun s => Ultrafilter.eventually_exists_iff.2 ((hr s).imp fun q => (hK _).1)
  refine ⟨V, hK, ?_⟩
  filter_upwards [h1, h3, hV] with m h1 h3 hV
  refine ⟨Subgroup.isOpen_mono (fun x hx => (hV x).1 (h1 x hx)) (M.isOpen m),
    Nat.card_le_card_of_surjective (fun q => (r q m : GQ ⧸ V m)) fun x => ?_⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  exact (h3 x).imp fun _ => QuotientGroup.eq.2

theorem hermite_lim (p : ℕ) {T : Set (Germ (NatHyperfilter : Filter ℕ) ℕ)} (hT : T.Finite) (n : ℕ) :
    ∃ N hN, ∀ K : LimitField p, K.toSubgroup.index ≤ n →
      (∀ w : Place p, (w.char ∈ T → w.IsMoving) → w.I ≤ K) → fixed p N hN ≤ K := by
  have hB := hT.preimage (f := Germ.const) fun _ _ _ _ h => Germ.const_inj.1 h
  obtain ⟨N, -, hN, H⟩ := GQ.hermite hB.toFinset n
  refine ⟨N, hN, fun K hn hK g hg => ?_⟩
  obtain ⟨V, hV, h1⟩ := exists_seq K
  have h2 : ∀ᶠ m in NatHyperfilter, ∀ v : QPlace, v.char ∉ hB.toFinset → ∀ x, x ∈ v.I → x ∈ V m :=
    los fun v => Ultrafilter.eventually_imp.2 fun hv => los fun s => Ultrafilter.eventually_imp.2 fun hs =>
      (hV s).1 (hK (Place.ofSeq p v) (fun h ⟨l, hl⟩ => by
        obtain ⟨m, h1, rfl⟩ := (hv.and (char_eq_const.1 hl)).exists
        exact h1 (hB.mem_toFinset.2 (by rwa [hl] at h))) ((Place.I_ofSeq v).ge (mem_limSub hs)))
  obtain ⟨s, hs⟩ := approx g (K ⊓ fixed p N hN)
  rw [OpenSubgroup.mem_inf] at hs
  refine (mem_iff_of_near hs.1).1 ((hV s).2 ?_)
  filter_upwards [h1, h2, ofSeq_mem_fixed.1 ((mem_iff_of_near hs.2).2 hg)] with m h1 h2 h3
  exact H _ h1.1 (h1.2.trans hn) h2 h3

theorem exists_chars (hS : IsPrimeSet K S) : ∃ T : Set (Germ (NatHyperfilter : Filter ℕ) ℕ), T.Finite ∧
    ∀ w : Place p, w.char ∉ T → w ∉ S ∧ w.I ≤ K := by
  obtain ⟨R, hR, h⟩ := K.exists_level
  exact ⟨_, hS.finite.union hR.finite, fun w hw =>
    ⟨fun h => hw (.inl ⟨w, h, rfl⟩), h w fun h => hw (.inr ⟨w, h, rfl⟩)⟩⟩

theorem isFixedField_of_unramOutside (hK : IsFixedField K.toSubgroup) (hS : IsPrimeSet K S)
    (hf : ∀ w ∈ S, w.IsFixed) {L : LimitField p} (h : UnramOutside K L S) : IsFixedField L.toSubgroup := by
  obtain ⟨T, hT, H⟩ := exists_chars hS
  obtain ⟨N, hN, hle⟩ := hermite_lim p hT L.toSubgroup.index
  refine fun g hg => hle L le_rfl (fun w hw x hx => ?_) (mem_fixed.2 (hg ▸ one_mem _))
  by_cases hc : w.char ∈ T
  · exact h w (fun h => hw hc (hf w h)) ⟨hx, hK x (toAbsoluteGalois_eq_one_of_isMoving (hw hc) hx)⟩
  · exact h w (H w hc).1 ⟨hx, (H w hc).2 hx⟩

variable [hp : Fact p.Prime]

theorem exists_fixed_pow (K : LimitField p) : ∃ N : Subgroup GQ, N.Normal ∧ IsOpen (N : Set GQ) ∧
    ∃ n : ℕ, ∀ g, toAbsoluteGalois p g ∈ N → g ^ p ^ n ∈ K := by
  obtain ⟨M, hM⟩ := exists_le K
  obtain ⟨B, hB⟩ := M.bdd_index
  obtain ⟨N₀, hN₀, H⟩ := M.pro_p
  obtain ⟨N, hle⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hN₀ N₀.one_mem
  refine ⟨N.toSubgroup, inferInstance, N.isOpen, B, fun g hg => hM ?_⟩
  obtain ⟨s, hs⟩ := approx g (M.field ⊓ fixed p N.toSubgroup N.isOpen)
  rw [OpenSubgroup.mem_inf] at hs
  change _ ∈ M.field.toSubgroup
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← (QuotientGroup.eq (s := M.field.toSubgroup)).2 hs.1,
    ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, ← map_pow]
  refine (M.ofSeq_mem_field _).2 ((ofSeq_mem_fixed.1 ((mem_iff_of_near hs.2).2 hg)).mono fun m hm => ?_)
  obtain ⟨n, hn⟩ := H m _ (hle hm)
  rw [Pi.pow_apply]
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← orderOf_dvd_iff_pow_eq_one] at hn ⊢
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp.out).1 hn
  have := (M.U m).quotient_finite_of_isOpen (M.isOpen m)
  exact hj.dvd.trans (pow_dvd_pow p ((Nat.lt_pow_self hp.out.one_lt).le.trans
    (hj.ge.trans (orderOf_le_card.trans (hB m)))))

def Belongs (N : Subgroup GQ) (T : Set (Germ (NatHyperfilter : Filter ℕ) ℕ)) (L : LimitField p) : Prop :=
  (∃ n : ℕ, ∀ g, toAbsoluteGalois p g ∈ N → g ^ p ^ n ∈ L) ∧ ∀ w : Place p, w.char ∉ T → w.I ≤ L

variable {N : Subgroup GQ} {T : Set (Germ (NatHyperfilter : Filter ℕ) ℕ)}

theorem exists_dense (p : ℕ) [hp : Fact p.Prime] [hn : N.Normal] (hN : IsOpen (N : Set GQ)) (hT : T.Finite) :
    ∃ X : Set (𝔾 p), X.Finite ∧ ∀ L : LimitField p, Belongs N T L → ∀ g, ∃ γ ∈ Subgroup.closure X, γ⁻¹ * g ∈ L := by
  let N₁ := fixed p N hN
  have hn₁ : N₁.toSubgroup.Normal := hn.comap _
  obtain ⟨R, hR, hRI⟩ := exists_chars (isPrimeSet_empty N₁.toSubgroup)
  obtain ⟨N', hN', her⟩ := hermite_lim p (hT.union hR) (p * N₁.toSubgroup.index)
  let W := fixed p N' hN' ⊓ N₁
  have : ∀ c, (∃ w : Place p, w.char = c) → ∃ (τ : 𝔾 p) (w : Place p), w.char = c ∧ w.IsTau ⊤ τ :=
    fun c ⟨w, hw⟩ => (exists_isTau ⊤ w).imp fun _ h => ⟨w, hw, h⟩
  choose! τ hτ using this
  refine ⟨Set.range (fun q : 𝔾 p ⧸ W.toSubgroup => q.out) ∪ τ '' (T ∪ R),
    (Set.finite_range _).union ((hT.union hR).image _), fun L ⟨⟨n, hpow⟩, hI⟩ => ?_⟩
  set Γ := Subgroup.closure (Set.range (fun q : 𝔾 p ⧸ W.toSubgroup => q.out) ∪ τ '' (T ∪ R))
  have hW : ∀ g, ∃ γ ∈ Γ, γ⁻¹ * g ∈ fixed p N' hN' ∧ γ⁻¹ * g ∈ N₁ := fun g =>
    ⟨(g : 𝔾 p ⧸ W.toSubgroup).out, Subgroup.subset_closure (.inl ⟨_, rfl⟩),
      (QuotientGroup.eq (s := W.toSubgroup)).1 (QuotientGroup.out_eq' _)⟩
  let L₀ := L.toSubgroup.normalCore
  have ho : IsOpen ((Γ ⊔ L₀ : Subgroup _) : Set (𝔾 p)) := Subgroup.isOpen_mono le_sup_right
    (L₀.isOpen_of_isClosed_of_finiteIndex (Subgroup.normalCore_isClosed _ L.isClosed))
  suffices N₁.toSubgroup ≤ Γ ⊔ L₀ by
    intro g
    obtain ⟨γ, hγ, -, h⟩ := hW g
    obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup_of_normal_right.1
      ((mul_mem_cancel_left (inv_mem (Subgroup.mem_sup_left hγ))).1 (this h))
    exact ⟨a, ha, by rw [inv_mul_cancel_left]; exact Subgroup.normalCore_le _ hb⟩
  by_contra hne
  obtain ⟨U, hU, hUn, hUi⟩ := exists_index_prime (p := p) (L₀.subgroupOf N₁) ((Γ ⊔ L₀).subgroupOf N₁)
    (fun g => ⟨n, fun b => by simpa using hpow _ (hn₁.conj_mem _ g.2 b)⟩)
    (Subgroup.comap_mono le_sup_right) (mt Subgroup.subgroupOf_eq_top.1 hne)
  have hle : (Γ ⊔ L₀) ⊓ N₁.toSubgroup ≤ U.map N₁.toSubgroup.subtype := fun x hx => ⟨⟨x, hx.2⟩, hU hx.1, rfl⟩
  let U' : LimitField p := ⟨U.map N₁.toSubgroup.subtype, Subgroup.isOpen_mono hle (ho.inter N₁.isOpen)⟩
  have h1 := her U' (by rw [Subgroup.index_map_subtype, hUi]) fun w hw x hx => by
    by_cases hc : w.char ∈ T ∪ R
    · obtain ⟨w₀, e, ht⟩ := hτ _ ⟨w, rfl⟩
      obtain ⟨g, rfl⟩ := Place.char_eq_iff.1 e
      have h2 := I_le (Place.isMoving_smul.1 (hw hc)) ht (Subgroup.isClosed_of_isOpen _ ho)
        (Subgroup.mem_sup_left (Subgroup.subset_closure (.inr ⟨_, hc, rfl⟩))) ⟨Place.mem_I_smul.1 hx, trivial⟩
      obtain ⟨γ, hγ, -, h⟩ := hW g
      have hγ' : γ ∈ Γ ⊔ L₀ := Subgroup.mem_sup_left hγ
      refine ⟨_, hUn.conj_mem ⟨γ * (g⁻¹ * x * g) * γ⁻¹, (mem_fixed (hN := hN)).2 (by simp [toAbsoluteGalois_eq_one_of_isMoving (hw hc) hx])⟩
        (hU ((Γ ⊔ L₀).mul_mem (mul_mem hγ' h2) (inv_mem hγ'))) ⟨g * γ⁻¹, hn₁.mem_comm h⟩, ?_⟩
      simp [mul_assoc]
    · exact hle ⟨Subgroup.mem_sup_right fun b => hI (b • w) (by simpa using fun h => hc (.inl h))
        (Place.conj_mem_I_smul.2 hx), (hRI w fun h => hc (.inr h)).2 hx⟩
  refine hp.out.ne_one (hUi.symm.trans (Subgroup.index_eq_one.2 (eq_top_iff.2 fun g _ => ?_)))
  obtain ⟨γ, hγ, h2, h3⟩ := hW g
  obtain ⟨y, hy, e⟩ := (mem_iff_of_near (h1 h2)).1 (hle ⟨Subgroup.mem_sup_left hγ, (mem_iff_of_near h3).2 g.2⟩)
  exact Subtype.ext e ▸ hy

theorem finite_belongs (p : ℕ) [Fact p.Prime] [N.Normal] (hN : IsOpen (N : Set GQ)) (hT : T.Finite) (d : ℕ) :
    {L : LimitField p | Belongs N T L ∧ L.toSubgroup.index = d}.Finite := by
  obtain ⟨X, hX, H⟩ := exists_dense p hN hT
  have := hX.to_subtype
  have : ∀ L : {L : LimitField p | Belongs N T L ∧ L.toSubgroup.index = d},
      ∃ (f : 𝔾 p →* Equiv.Perm (Fin d)) (i : Fin d), ∀ g, g ∈ L.1 ↔ f g i = i := fun L => by
    let e : 𝔾 p ⧸ L.1.toSubgroup ≃ Fin d := Finite.equivFinOfCardEq L.2.2
    exact ⟨e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom _ _), e (1 : 𝔾 p), fun g => by
      simp [QuotientGroup.eq]⟩
  choose f i hf using this
  have key : ∀ A B, (X.restrict (f A), i A) = (X.restrict (f B), i B) → A.1 ≤ B.1 := fun A B e g hg => by
    obtain ⟨⟨a, ha⟩, ha'⟩ := A.2.1
    obtain ⟨⟨b, hb⟩, hb'⟩ := B.2.1
    obtain ⟨γ, hγ, h⟩ := H (A.1 ⊓ B.1) ⟨⟨a + b, fun g hg => OpenSubgroup.mem_inf.2
      ⟨by rw [pow_add, pow_mul]; exact pow_mem (ha g hg) _, by rw [pow_add, pow_mul']; exact pow_mem (hb g hg) _⟩⟩,
      fun w hw => le_inf (ha' w hw) (hb' w hw)⟩ g
    rw [OpenSubgroup.mem_inf] at h
    rw [Prod.mk.injEq] at e
    rwa [← mem_iff_of_near h.2, hf, ← e.2, ← MonoidHom.eqOn_closure (f := f A) (g := f B)
      (fun x hx => congrFun e.1 ⟨x, hx⟩) hγ, ← hf, mem_iff_of_near h.1]
  exact Finite.of_injective (fun A => (X.restrict (f A), i A)) fun A B e =>
    Subtype.ext (le_antisymm (key A B e) (key B A e.symm))

theorem exists_belongs (hS : IsPrimeSet K S) : ∃ (N : Subgroup GQ) (T : Set _), N.Normal ∧ IsOpen (N : Set GQ) ∧
    T.Finite ∧ ∀ L : LimitField p, IsGalPExt p K.toSubgroup L → UnramOutside K L S → Belongs N T L := by
  obtain ⟨N, hn, hN, a, ha⟩ := exists_fixed_pow K
  obtain ⟨T, hT, H⟩ := exists_chars hS
  refine ⟨N, T, hn, hN, hT, fun L hL hu => ⟨?_, fun w hw x hx => hu w (H w hw).1 ⟨hx, (H w hw).2 hx⟩⟩⟩
  obtain ⟨b, hb⟩ := hL.pow_mem
  exact ⟨a + b, fun g hg => by rw [pow_add, pow_mul]; exact hb _ (ha g hg)⟩

theorem finite_pExt (hS : IsPrimeSet K S) (d : ℕ) :
    {L : LimitField p | IsGalPExt p K.toSubgroup L ∧ UnramOutside K L S ∧ L.toSubgroup.relIndex K ≤ d}.Finite := by
  obtain ⟨N, T, hn, hN, hT, H⟩ := exists_belongs hS
  refine ((Set.finite_Iic (d * K.toSubgroup.index)).biUnion fun n _ => finite_belongs p hN hT n).subset
    fun L hL => Set.mem_iUnion₂.2 ⟨_, ?_, H L hL.1 hL.2.1, rfl⟩
  rw [← Subgroup.relIndex_mul_index hL.1.le]
  exact Nat.mul_le_mul_right _ hL.2.2

theorem exists_generators (hS : IsPrimeSet K S) : ∃ s : Finset (𝔾 p), (∀ g ∈ s, g ∈ K) ∧
    ∀ L : LimitField p, IsGalPExt p K.toSubgroup L → UnramOutside K L S →
      Subgroup.closure (s : Set (𝔾 p)) ⊔ L.toSubgroup = K := by
  obtain ⟨N, T, hn, hN, hT, H⟩ := exists_belongs hS
  obtain ⟨X, hX, hd⟩ := exists_dense p hN hT
  have := hX.to_subtype
  obtain ⟨s, hs⟩ : (K.toSubgroup ⊓ Subgroup.closure X).FG := by
    rw [← Subgroup.subgroupOf_map_subtype, ← Group.fg_iff_subgroup_fg]
    exact Group.fg_of_surjective (MonoidHom.subgroupMap_surjective _ _)
  refine ⟨s, fun g hg => (hs.le (Subgroup.subset_closure hg)).1, fun L hL hu => ?_⟩
  rw [hs]
  refine le_antisymm (sup_le inf_le_left hL.le) fun g hg => ?_
  obtain ⟨γ, hγ, h⟩ := hd L (H L hL hu) g
  rw [← mul_inv_cancel_left γ g]
  exact Subgroup.mul_mem_sup ⟨(mem_iff_of_near (K := K) (hL.le h)).2 hg, hγ⟩ h

theorem cl_fg (hS : IsPrimeSet K S) :
    ∃ s : Finset (Cl K S), (Subgroup.closure (s : Set (Cl K S))).topologicalClosure = ⊤ := by
  classical
  obtain ⟨s, hs, H⟩ := exists_generators hS
  refine ⟨s.image (cl K S), (ProfiniteGrp.closedSubgroup_eq_sInf_open
    ⟨_, Subgroup.isClosed_topologicalClosure _⟩).trans (sInf_eq_top.2 ?_)⟩
  rintro U ⟨hU, hle⟩
  let L : LimitField p := ⟨(U.comap (toCl K S).toMonoidHom).map K.toSubgroup.subtype,
    K.isOpen.isOpenMap_subtype_val _ (hU.preimage (toCl K S).continuous)⟩
  have hm : ∀ x ∈ K.toSubgroup, cl K S x ∈ U → x ∈ L := fun x hx h => ⟨⟨x, hx⟩, by rwa [cl_of_mem hx] at h, rfl⟩
  obtain ⟨n, hn⟩ := Cl.exists_pow_mem ⟨U, hU⟩
  have h1 := H L ⟨L.isOpen, Subgroup.map_subtype_le _, by
    rintro h hh _ ⟨u, hu, rfl⟩
    exact ⟨_, Subgroup.Normal.conj_mem inferInstance u hu ⟨h, hh⟩, rfl⟩,
    n, fun h hh => ⟨⟨h, hh⟩ ^ p ^ n, Subgroup.mem_comap.2 (by rw [map_pow]; exact hn _), rfl⟩⟩
    fun w hw x hx => hm x hx.2 (by rw [cl_eq_one_of_mem_I hw hx.1]; exact one_mem _)
  have h2 := h1.ge.trans (sup_le ((Subgroup.closure_le _).2 fun x hx => hm x (hs x hx)
    (hle (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (Finset.mem_image_of_mem _ hx))))) le_rfl)
  refine eq_top_iff.2 fun a _ => ?_
  obtain ⟨g, rfl⟩ := toCl_surjective _ _ a
  obtain ⟨y, hy, e⟩ := h2 g.2
  exact Subtype.ext e ▸ hy

theorem countable_unramOutside (hS : IsPrimeSet K S) : {L : LimitField p | UnramOutside K L S}.Countable := by
  obtain ⟨T, hT, H⟩ := exists_chars hS
  refine (GQ.countable_open.biUnion fun N hN => Set.countable_iUnion fun _ : N.Normal =>
    Set.countable_iUnion fun d => (finite_belongs p hN hT d).countable).mono fun L hu => ?_
  obtain ⟨N, hn, hN, ha⟩ := exists_fixed_pow L
  simp only [Set.mem_iUnion]
  exact ⟨N, hN, hn, _, ⟨ha, fun w hw x hx => hu w (H w hw).1 ⟨hx, (H w hw).2 hx⟩⟩, rfl⟩

omit hp in
theorem chebotarevQ (g : 𝔾 p) {𝓜 : Set (LimitField p)} (h𝓜 : 𝓜.Countable)
    {X : Set (Germ (NatHyperfilter : Filter ℕ) ℕ)} (hX : X.Countable) :
    ∃ (w : Place p) (φ : 𝔾 p), w.IsMoving ∧ w.char ∉ X ∧ w.IsFrobQ φ ∧ toAbsoluteGalois p φ = toAbsoluteGalois p g ∧
      ∀ M ∈ 𝓜, (∀ h : 𝔾 p, (h • w).I ≤ M) ∧ w.I ≤ M ∧ g⁻¹ * φ ∈ M := by
  obtain ⟨c, hc⟩ := Set.countable_iff_exists_subset_range.1 hX
  obtain ⟨v, s, hb, hs, H⟩ := chebotarev_seq g (h𝓜.union (Set.countable_range fun z : Qb =>
    fixed p _ (stabilizer_isOpen_of_isIntegral z))) fun m => m + ∑ i ∈ Finset.range m, Quot.out (c i) m
  replace H := fun K hK => show (∀ h : 𝔾 p, (h • Place.ofSeq p v).I ≤ OpenSubgroup.toSubgroup K) ∧
      (Place.ofSeq p v).I ≤ K.toSubgroup ∧ g⁻¹ * ofSeq p s ∈ K by
    obtain ⟨M, hM, hI, h⟩ := H K hK
    exact ⟨fun a x hx => hM (by
      simpa [mul_assoc] using Subgroup.Normal.conj_mem inferInstance _ (hI (Place.mem_I_smul.1 hx)) a),
      hI.trans hM, hM (by simpa using inv_mem h)⟩
  refine ⟨Place.ofSeq p v, ofSeq p s, isMoving_iff.2 fun n => (ae_ge n).mono fun m hm => by
    have := hb m; omega, fun h => ?_, Place.isFrobQ_ofSeq hs, ?_, fun M hM => H M (.inl hM)⟩
  · obtain ⟨i, hi⟩ := hc h
    have h1 : ∀ᶠ m in NatHyperfilter, Quot.out (c i) m = (v m).char :=
      Germ.coe_eq.1 ((Quot.out_eq (c i)).trans (hi.trans (Place.char_ofSeq v)))
    obtain ⟨m, h1, h2⟩ := (h1.and (ae_ge (i + 1))).exists
    have h3 := Finset.single_le_sum (f := fun i => Quot.out (c i) m) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 h2)
    have := hb m
    omega
  · rw [eq_comm, ← inv_mul_eq_one, ← map_inv, ← map_mul]
    exact AlgEquiv.ext fun z => (H _ (.inr ⟨z, rfl⟩)).2.2

theorem chebotarev (hS : IsPrimeSet K S) (hg : g ∈ K) {𝓜 : Set (LimitField p)} (h𝓜 : 𝓜.Countable) :
    ∃ q : Marked p, q.IsOver K ∧ q.w.D ≤ K ∧ q.w.tame q.τ = 1 ∧ (∀ h : 𝔾 p, h • q.w ∉ S) ∧
      g⁻¹ * q.φ ∈ ramKer K S ∧ eps p q.φ = eps p g ∧ toAbsoluteGalois p q.φ = toAbsoluteGalois p g ∧
      ∀ M ∈ 𝓜, (∀ h : 𝔾 p, (h • q.w).I ≤ M) ∧ g⁻¹ * q.φ ∈ M := by
  obtain ⟨w, φ, hw, hX, hφ, e, H⟩ := chebotarevQ g (h𝓜.union (countable_unramOutside hS)) hS.finite.countable
  obtain ⟨τ, hτ, h1⟩ := tame_surjOn hw.not_mem_pPlaces 1
  obtain ⟨-, hI, hK⟩ := H K (.inr fun _ _ => inf_le_right)
  rw [← Place.isFrob_top] at hφ
  have hD : w.Split ⊤ K := Place.IsFrob.D_le (K := ⊤) hφ K.isClosed (inf_le_left.trans hI) ((mem_iff_of_near hK).1 hg)
  refine ⟨⟨w, τ, φ⟩, ⟨hw, ⟨⟨hτ, hI hτ⟩, fun _ _ => h1.dvd.trans (one_dvd _)⟩, (hD.isFrob_iff le_top).2 hφ⟩,
    fun x hx => hD ⟨hx, trivial⟩, h1, fun h hh => hX ⟨_, hh, Place.char_smul _ _⟩, ?_, congrArg (padicCyclotomicCharacter₂ p) e, e,
    fun M hM => (H M (.inl hM)).imp_right And.right⟩
  refine (ProfiniteGrp.closedSubgroup_eq_sInf_open ⟨_, isClosed_ramKer K.toSubgroup S⟩).ge
    (Subgroup.mem_sInf.2 fun U hU => ?_)
  exact (H ⟨U, hU.1⟩ (.inr fun w hw => (I_le_ramKer _ hw).trans hU.2)).2.2

end ArtinSoluble.Cheb
