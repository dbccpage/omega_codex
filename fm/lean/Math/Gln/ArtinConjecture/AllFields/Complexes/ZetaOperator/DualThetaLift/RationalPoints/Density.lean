import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DualThetaLift.TrivialModuleCorrespondence
import Gln.ArtinConjecture.AllFields.Chains.Duality
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.DualThetaLift.RationalPointClass
open Ch ArtinAllFields.Cx Lc Topology
open scoped Matrix
variable {p n : ℕ} [Fact p.Prime] {K R G I : Type} [Field K] [NumberField K] [CommRing R] [Group G] {X : Side p K} {S : Set (Pl K)}
open Cut Fn

section
variable {𝒜 ℬ Y : Type} {𝔉 𝔊 : Fib G I} {D : ℕ} {α : G →* Equiv.Perm 𝒜} {good : Set 𝒜} {f g : List 𝒜 → List I → ℤ}
  {ρ : Representation R G (Y → R)} {mv : G →* Equiv.Perm Y} {𝒮 : Submodule R (Y → R)} {ℓ : Y → 𝒜} {σ σ' : Y → R} {π : I → I}

theorem isMap_mor (m : Mor 𝔉 𝔊 id π) : (𝔉.sys (fun γ => ρ γ) 𝒮).IsMap (𝔊.sys (fun γ => ρ γ) 𝒮) id π id :=
  ⟨m.act, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl,
    fun s n _ h => Fn.mem_sub.2 ((Fn.mem_sub.1 h).imp_right fun o z => m.ok s n (o z)),
    fun s n _ h k => Fn.mem_null.2 fun z => m.bd s n ((Fn.mem_sub.1 h).2 z) (Fn.mem_null.1 k z)⟩

theorem co_map [TopologicalSpace R] [DiscreteTopology R] (m : Mor 𝔉 𝔊 id π) (v : 𝔉.Valid) (w : 𝔊.Valid) {u} (c : Cell 𝔊 u) (y x) :
    HasSum (fun t => if List.map π t = u then co 𝔉 ρ 𝒮 x t y else 0) (co 𝔊 ρ 𝒮 (Sys.map _ _ π id x) u y) := by
  induction x using Sys.Ch.ind with
  | add x x' a b => simpa only [map_add, Pi.add_apply, ite_add_zero] using a.add b
  | of s b h =>
    obtain rfl | ne := eq_or_ne s []
    · simp
    obtain rfl | nz := eq_or_ne b 0
    · simp
    have e (γ) : (s.map (𝔉.act γ)).map π = (s.map π).map (𝔊.act γ) := by simp [m.act]
    rw [(isMap_mor m).map_of h, co_of v h, co_of w ((isMap_mor m).sub s ne b h)]
    by_cases k : ∃ γ, (s.map π).map (𝔊.act γ) = u
    · obtain ⟨γ, rfl⟩ := k
      have o := v.admissibleAct γ s ((Fn.mem_sub.1 h).2 nz)
      convert hasSum_single (s.map (𝔉.act γ)) _ using 1
      · rw [if_pos (e γ), gen_mv v, gen_mv w, if_pos ((cell_mv w).1 c), if_pos <| (cell_mv v).1 ⟨by simpa, o, fun b => c.2.2 (e γ ▸ m.bd _ (by simpa) o b)⟩]; rfl
      refine fun t nt => ite_eq_right_iff.2 fun q => congrFun (gen_off ?_) y
      rintro ⟨δ, rfl⟩
      obtain ⟨i, hi⟩ := s.exists_mem_of_ne_nil ne
      rw [e, List.map_inj_left] at q
      exact nt (by rw [inv_mul_eq_one.1 (w.free (γ⁻¹ * δ) (π i) (by rw [w.act_mul, q _ (List.mem_map_of_mem hi), ← w.act_mul, inv_mul_cancel, w.act_one]))])
    · rw [gen_off k]
      exact hasSum_zero.congr_fun fun t => ite_eq_right_iff.2 fun q => by rw [gen_off fun ⟨γ, r⟩ => k ⟨γ, by rw [← e, r, q]⟩]; rfl

variable (s : IsSoft α good ρ mv 𝒮 ℓ) (hσ : IsSection α ρ 𝒮 ℓ σ)
include s hσ

theorem co_cls (h : 𝔉.IsFam D α good f) : co 𝔉 ρ 𝒮 (𝔉.cls f ℓ (Sys.of _) σ) = topCycle f ℓ σ := (isCh_topCycle_and_del_eq_zero s h hσ).1.mixed.funOfChain_chainOfFun h.valid

theorem cls_add (a : IsSection α ρ 𝒮 ℓ σ') (b : IsSection α ρ 𝒮 ℓ (σ + σ')) (h : 𝔉.IsFam D α good f) :
    𝔉.cls f ℓ (𝔉.sys (fun γ => ρ γ) 𝒮).of (σ + σ') = 𝔉.cls f ℓ (Sys.of _) σ + 𝔉.cls f ℓ (Sys.of _) σ' := co_inj h.valid s.stable <| by
  rw [map_add, co_cls s hσ h, co_cls s a h, co_cls s b h]; exact funext₂ fun _ _ => smul_add _ _ _

theorem map_cls (m : Mor 𝔉 𝔊 id π) (h : 𝔉.IsFam D α good f) : (𝔉.sys (fun γ => ρ γ) 𝒮).map (𝔊.sys (fun γ => ρ γ) 𝒮) π id (𝔉.cls f ℓ (Sys.of _) σ) =
    𝔉.cls f ℓ (fun t => Sys.of _ (t.map π)) σ := h.desc_cls s hσ ((isMap_mor m).isCo (Sys.isCo_of _))

theorem cls_push (m : Mor 𝔉 𝔊 id π) (h : 𝔉.IsFam D α good f) (k : 𝔊.IsFam D α good g) (e : ∀ a ∈ good, g [a] = 𝔊.keep (Cut.push π (f [a]))) :
    𝔉.cls f ℓ (fun t => (𝔊.sys (fun γ => ρ γ) 𝒮).of (t.map π)) σ = 𝔊.cls g ℓ (Sys.of _) σ := co_inj k.valid s.stable <| funext fun u => by
  let _ : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  by_cases c : Cell 𝔊 u; swap
  · simp only [(mixed_co k.valid s.stable _).cell u c]
  rw [← map_cls s hσ m h]
  refine funext fun y => (co_map m h.valid k.valid c y _).unique ?_
  rw [co_cls s hσ h, co_cls s hσ k]
  by_cases z : σ y = 0
  · simp [topCycle, z]
  have gd := (soft_lat s hσ.cut y z).1
  simpa [topCycle, e _ gd] using ((Mor.per (q := .refl G) m h.valid k.valid (Δ' := stab α [ℓ y]) (fun _ => .rfl)
    (h.per [ℓ y] (by simpa))).2.2 u c.2.2).smul_const (σ y)

theorem soft_comp {β : G →* Equiv.Perm ℬ} {gd} {e : 𝒜 → ℬ} (i : e.Injective) (m : e '' good ⊆ gd) (q : ∀ γ a, e (α γ a) = β γ (e a)) :
    IsSoft β gd ρ mv 𝒮 (e ∘ ℓ) ∧ IsSection β ρ 𝒮 (e ∘ ℓ) σ := by
  have c {h : Y → R} (k : ∀ a, {y | ℓ y = a}.indicator h ∈ 𝒮) (b) : {y | e (ℓ y) = b}.indicator h ∈ 𝒮 := by
    by_cases! r : ∃ a, e a = b
    · obtain ⟨a, rfl⟩ := r; simpa only [i.eq_iff] using k a
    · simp [r, ← Pi.zero_def]
  obtain ⟨T, t⟩ := hσ.fin
  exact ⟨⟨s.act, s.stable, fun h a y z => (s.lat h a y z).imp (fun g => m ⟨_, g, rfl⟩) fun k γ => by simp [k, q], fun h a => c (s.cut h a),
    fun h a => by rw [Set.image_comp]; exact (s.fin h a).image e⟩, hσ.inv, c hσ.cut, T.image e,
    fun y z => (t y z).imp fun γ h => Finset.mem_image.2 ⟨_, h, q _ _⟩⟩

omit s hσ in
theorem cls_sign (h : 𝔉.IsFund D α good f) (k : 𝔉.IsFund D α good g) : ∃ u : ℤˣ, ∀ (R Y : Type) [CommRing R] (ρ : Representation R G (Y → R)) (mv 𝒮 ℓ σ),
    IsSoft α good ρ mv 𝒮 ℓ → IsSection α ρ 𝒮 ℓ σ → ∃ y : (𝔉.sys (fun γ => ρ γ) 𝒮).Ch, 𝔉.cls f ℓ (Sys.of _) σ = (u : ℤ) • 𝔉.cls g ℓ (Sys.of _) σ + d y := by
  obtain ⟨u, F, hF, l, r⟩ := h.glue k h.comm
  replace l (a) : F [.inl a] = f [a] := l [a]
  replace r (a) : F [.inr a] = u • g [a] := r [a]
  refine ⟨u, fun R Y _ ρ mv 𝒮 ℓ σ s hσ => ?_⟩
  have c {e} := soft_comp s hσ (β := (Equiv.Perm.sumCongrHom 𝒜 𝒜).comp (α.prod α)) (gd := .inl '' good ∪ .inr '' good) (e := e)
  obtain ⟨a, b⟩ := c Sum.inr_injective Set.subset_union_right fun _ _ => rfl
  obtain ⟨y, e⟩ := (hF.cls_congr a (c Sum.inl_injective Set.subset_union_left fun _ _ => rfl).1 b).2
  refine ⟨y, .trans (by simp only [Fib.cls, Function.comp, l]) (e.trans (congrArg (· + _) (co_inj h.valid s.stable ?_)))⟩
  rw [map_zsmul, co_cls a b hF.1, co_cls s hσ k.1]
  ext; simp [topCycle, r, Units.smul_def, mul_assoc]
end

variable {s : List (FibreVertex₂ K n)} {F : CoordSubspace K n} {i k : ℕ}

theorem shares_lo (h : Shares s (F, i)) (l : i ≤ k) : Shares (s.map (relabel k)) (F, i) :=
  List.forall_mem_map.2 fun v m => ⟨_, h v m, Prod.ext rfl (if_pos l)⟩
theorem shares_hi (h : Shares s (F, i + 1)) (l : k ≤ i) : Shares (s.map (relabel k)) (F, i) :=
  List.forall_mem_map.2 fun v m => ⟨_, h v m, Prod.ext rfl (if_neg l.not_gt)⟩

theorem mor_relabel (l : k ≤ n) : Mor (fib K n (n + 1)) (fib K n n) id (relabel k) where
  act γ v := Vx.ext rfl (Set.image_comm fun _ => rfl)
  ok s _ o i a b := (le_total i k).elim (fun l => (o i a (by omega)).imp fun _ h => shares_lo h l)
    fun l => (o (i + 1) (by omega) (by omega)).imp fun _ h => shares_hi h l
  bd s _ _ := .imp fun _ => .imp (.imp_right (shares_lo · k.zero_le)) (.imp_right (shares_hi · l))

theorem bd_cut {E} (h : Shares s (E, n)) (ne : s ≠ []) : (cut (n + 1) (⊤ : CoordSubspace K n) n).bd s → (fib K n n).bd s := by
  rintro ⟨⟨F, i⟩, sh, e | e | e, a, b, c⟩ <;> dsimp only at e <;> subst i
  · exact ⟨F, .inl ⟨by simpa using a, sh⟩⟩
  · exact ⟨F, .inr ⟨by simpa using b, sh⟩⟩
  obtain ⟨v, m⟩ := s.exists_mem_of_ne_nil ne
  exact ⟨E, .inr ⟨fun e => c (by simpa [e] using v.chain.total (h v m) (sh v m)), h⟩⟩

def Keeps (s t : List (FibreVertex₂ K n)) : Prop := ∀ ⦃F i⦄, Shares s (F, i) → i ≤ n → Shares t (F, i)
theorem Keeps.ok {t} (h : Keeps s t) (o : (fib K n n).ok s) : (fib K n n).ok t := fun i a b => (o i a b).imp fun _ k => h k b.le
theorem Keeps.bd {t} (h : Keeps s t) : (fib K n n).bd s → (fib K n n).bd t := .imp fun _ => .imp (.imp_right (h · n.zero_le)) (.imp_right (h · le_rfl))

def back (v : FibreVertex₂ K n) : FibreVertex₂ K n := ⟨v.g, insert (⊤, n) {x ∈ v.fl | x.2 ≤ n}, (v.chain.mono fun _ h => h.1).insert fun _ h _ => .inr ⟨le_top, h.2⟩⟩

variable (n X) in
theorem exists_push [NeZero n] : ∃ g, (fib K n n).IsFund (dimX K n) X.latAct X.good g ∧
    ∀ a ∈ X.good, g [a] = (fib K n n).keep (Cut.push (relabel n) (X.fund n (n + 1) [a])) := by
  have := X.totallyComplex
  have z := NeZero.ne n
  let q : par (⊤ : CoordSubspace K n) ≃* GeneralLinearOver K n := ⟨⟨Subtype.val, fun γ => ⟨γ, mem_par.2 (OrderIso.map_top _)⟩, fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl⟩
  have m := mor_relabel (K := K) (le_refl n)
  have kr (s : List (FibreVertex₂ K n)) : Keeps s (s.map (relabel n)) := fun _ _ => shares_lo
  have kb (s : List (FibreVertex₂ K n)) : Keeps s (s.map back) := fun _ _ h l => List.forall_mem_map.2 fun v m => .inr ⟨h v m, l⟩
  have kk {f g : FibreVertex₂ K n → FibreVertex₂ K n} (a : ∀ s, Keeps s (s.map f)) (b : ∀ s, Keeps s (s.map g)) (s) : Keeps s (s.map id ++ s.map (g ∘ f)) :=
    fun _ _ h l => by simpa using shares_append.2 ⟨h, b _ (a s h l) l⟩
  have ok {s} : (cut (n + 1) (⊤ : CoordSubspace K n) n).ok s ↔ (fib K n n).ok s ∧ Shares s (⊤, n) := and_congr_left fun h =>
    ⟨fun o i a b => o i a (by omega), fun o i a b => (Nat.lt_succ_iff_lt_or_eq.1 b).elim (o i a) fun e => ⟨⊤, by rwa [e]⟩⟩
  have bd {s} : (fib K n n).bd s → (cut (n + 1) (⊤ : CoordSubspace K n) n).bd s := by
    rintro ⟨F, ⟨a, h⟩ | ⟨a, h⟩⟩ <;> exact ⟨_, h, by simp [a, z, z.symm]⟩
  have ac (γ : GeneralLinearOver K n) (v : FibreVertex₂ K n) : back (γ • v) = γ • back v := Vx.ext rfl (Set.ext fun (F, i) => by rw [Cut.mem_smul]; simp [back, Cut.mem_smul])
  have E : IsPairHomotopyEquiv (cut (n + 1) ⊤ n) (fib K n n) (relabel n) q := ⟨valid_cut, valid_fib,
    ⟨fun γ => m.act γ, fun s n o => m.ok s n o.1, fun s n o b => (kr s).bd (bd_cut o.2 n b)⟩, back,
    ⟨ac, fun s _ o => ok.2 ⟨(kb s).ok o, List.forall_mem_map.2 fun _ _ => .inl rfl⟩, fun s _ _ b => bd ((kb s).bd b)⟩,
    ⟨fun _ _ => rfl, fun γ v => (congrArg back (m.act γ v)).trans (ac _ _), fun s _ o => ok.2 ⟨(kk kr kb s).ok (ok.1 o).1,
      shares_append.2 ⟨by simpa using o.2, List.forall_mem_map.2 fun _ _ => .inl rfl⟩⟩, fun s n o b => bd ((kk kr kb s).bd (bd_cut o.2 n b))⟩,
    fun _ _ => rfl, fun γ v => (congrArg (relabel n) (ac γ v)).trans (m.act _ _), fun s _ => (kk kb kr s).ok, fun s _ _ => (kk kb kr s).bd⟩
  refine ⟨_, E.isFund (α := X.latAct) ((X.isFund n (n + 1)).cut ⊤ (NeZero.pos n) n.lt_succ_self), fun a g => funext fun u => ?_⟩
  unfold Fib.keep
  refine ite_congr rfl (fun c => push_congr fun t e => ite_eq_left_iff.2 fun h => by_contra fun ne => h ?_) fun _ => rfl
  obtain ⟨l, o, -⟩ := ((X.isFund n (n + 1)).per [a] (by simpa)).supp t (Ne.symm ne)
  obtain ⟨F, sh⟩ := o n (NeZero.pos n) n.lt_succ_self
  have nb := mt (bd_cut sh (by rintro rfl; simp at l)) (mt (kr t).bd (e ▸ c.2))
  exact ⟨cut_admissible_of_not_boundary (NeZero.pos n) n.lt_succ_self t o nb, nb⟩

theorem relabel_any [NeZero n] {Y : Type} {ρ : Representation R (GeneralLinearOver K n) (Y → R)} {mv 𝒮 ℓ σ} (s : IsSoft X.latAct X.good ρ mv 𝒮 ℓ)
    (h : IsSection X.latAct ρ 𝒮 ℓ σ) (l : k ≤ n) : ∃ y : ((fib K n n).sys (fun γ => ρ γ) 𝒮).Ch,
    (fib K n (n + 1)).cls (X.fund n (n + 1)) ℓ (fun t => Sys.of _ (t.map (relabel k))) σ =
      (fib K n (n + 1)).cls (X.fund n (n + 1)) ℓ (fun t => Sys.of _ (t.map (relabel n))) σ + d y := by
  have f := (X.isFund n (n + 1)).1
  induction l using Nat.decreasingInduction with
  | self => exact ⟨0, by simp⟩
  | of_succ k l ih =>
    obtain ⟨y, e⟩ := ih
    have a := mor_relabel (K := K) l.le; have b := mor_relabel (K := K) (k := k + 1) l
    have lo {s : List (FibreVertex₂ K n)} {F i} (l : i ≤ k) (h : Shares s (F, i)) := shares_append.2 ⟨shares_lo h l, shares_lo h (l.trans k.le_succ)⟩
    have hi {s : List (FibreVertex₂ K n)} {F i} (l : k < i) (h : Shares s (F, i + 1)) := shares_append.2 ⟨shares_hi h l.le, shares_hi (k := k + 1) h l⟩
    obtain ⟨w, r⟩ := ((isMap_mor a).prism (isMap_mor b) (valid_sys valid_fib s.stable) (valid_sys valid_fib s.stable) fun s _ x m =>
      ⟨Fn.mem_sub.2 ((Fn.mem_sub.1 m).imp_right fun o z i a b => (le_or_gt i k).elim (fun l => (o z i a (by omega)).imp fun _ => lo l)
        fun l => (o z (i + 1) (by omega) (by omega)).imp fun _ => hi l),
      fun m => Fn.mem_null.2 fun z => (Fn.mem_null.1 m z).imp fun _ => .imp (.imp_right (lo k.zero_le)) (.imp_right (hi l))⟩).cycle (f.d_cls s h).2
    rw [map_cls s h a f, map_cls s h b f, e] at r
    exact ⟨y + w, by rw [r, map_add, add_assoc]⟩

variable (X) in
theorem dense (lev : IsLev p S) {y : Mat K n n} (h : y ∈ invOn n S) {U} (u : U ∈ 𝓝 y) : ∃ γ, (X.emb γ).val ∈ U := by
  let N (y : Mat K n n) := idem S • (X.nat (onS S y)).val + idem Sᶜ • y
  obtain ⟨i, e⟩ := mem_invOn_and_onS_eq_part (S := S) (y := N y) (g := X.nat (onS S y)) (by simp [N, smul_smul])
  have c : ContinuousAt N (N y) := (((Units.continuous_val.comp (continuous_nat X)).continuousAt.comp (continuousAt_onS lev i)).const_smul (idem S)).add
    (continuousAt_id.const_smul (idem Sᶜ))
  have nn : N (N y) = y := by
    change _ • (X.nat (onS S (N y))).val + _ = _
    rw [e, X.nat_part, X.nat_nat, val_part, val_onS lev h]; simp [N, smul_smul, ← add_smul]
  have de : DenseRange fun m : Matrix (Fin n) (Fin n) K => m.map (algebraMap K (Af K)) := DenseRange.piMap fun _ : Fin n => ArtinSoluble.Z.K.Ad.dense_diag
  obtain ⟨m, a, b⟩ := de.mem_nhds (Filter.inter_mem (c.preimage_mem_nhds (nn.symm ▸ u)) ((open_invOn lev).mem_nhds i))
  obtain ⟨M, mx, le⟩ := exists_max_ideal_of_mem_nonunits (a := (p : NumberField.RingOfIntegers K)) fun h =>
    (Nat.prime_iff_prime_int.1 (Fact.out : p.Prime)).not_unit (IsUnit.of_map (algebraMap ℤ (NumberField.RingOfIntegers K)) _ (by rwa [map_natCast]))
  obtain ⟨γ, rfl⟩ : IsUnit m := m.isUnit_iff_isUnit_det.2 <| Ne.isUnit fun z =>
    b ⟨M, mx.isPrime, by rintro rfl; simp [NeZero.ne p] at le⟩ (lev.wild le) (by rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, z]; simp)
  have : X.emb γ = mix S (X.nat (onS S (rat γ).val), rat γ) := ga_ext fun v => by
    obtain ⟨_, _, -, -, e⟩ := X.quad
    rw [(mem_invOn_and_onS_eq_part rfl).2, X.nat_part, evalGL_mix, evalGL_part]
    split_ifs with m
    · rfl
    · simp [show v ∉ X.P from fun h => m (lev.wild (e.le h).1)]
  exact ⟨γ, by rw [this]; exact a⟩

theorem rat_mv (γ) (z : AdelicLatticeSpace p n S × Mat K n n) : latticeMatrixPermAction n X S γ z ∈ ratPts n X S ↔ z ∈ ratPts n X S :=
  (Equiv.mulRight γ).exists_congr fun δ => by rw [latticeMatrixPermAction_apply, Units.mul_inv_eq_iff_eq_mul]; simp

theorem bdd_le {T : Type} [TopologicalSpace T] {O : Set T} {f g : T → R} (h : f ∈ bddOn R O) (l : ∀ z, f z = 0 → g z = 0) : g ∈ bddOn R O :=
  let ⟨C, a, b, c⟩ := h; ⟨C, a, b, fun z m => l z (c z m)⟩

theorem mem_bddOn_of_isSch {T : Type} [TopologicalSpace T] {O : Set T} {f : T → R} (h : IsSch O f) : f ∈ bddOn R O :=
  have t := h.isTest (s := {0}ᶜ) (by simp)
  ⟨_, t.3, t.1, fun _ => not_not.1⟩

theorem section_le {O ℓ σ τ} (h : IsSection X.latAct (zetaRepresentation n R X S) (schwartzOn R O) ℓ σ) (i : ∀ γ, zetaRepresentation n R X S γ τ = τ) (l : ∀ z, σ z = 0 → τ z = 0) :
    IsSection X.latAct (zetaRepresentation n R X S) (bddOn R O) ℓ τ :=
  ⟨i, fun a => bdd_le (mem_bddOn_of_isSch (h.cut a)) fun z => by simp only [Set.indicator_apply_eq_zero]; exact (l z ∘ ·), h.fin.imp fun _ k y z => k y (mt (l y) z)⟩

theorem rat_rep (γ) (f : _ → R) : zetaRepresentation n R X S γ ((ratPts n X S).indicator f) = (ratPts n X S).indicator (zetaRepresentation n R X S γ f) := by
  ext z; simp only [zetaRepresentation_apply, Set.indicator, rat_mv]

theorem isMap_rat [Algebra ℤ_[p] R] : (schwartzZetaFibre n R X S).IsMap (boundedZetaFibre n R X S) id id (ratPts n X S).indicator := by
  have z {f : _ → R} (h : (ratPts n X S).indicator f ≠ 0) : f ≠ 0 := by rintro rfl; simp at h
  refine ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => Set.indicator_add' .., fun r f _ => Set.indicator_const_smul _ r f⟩, fun γ _ _ f _ => (rat_rep γ f).symm,
    fun s _ f m => ?_, fun s _ f _ m => ?_⟩ <;> rw [List.map_id]
  · exact Fn.mem_sub.2 ((Fn.mem_sub.1 m).imp (fun h => bdd_le (mem_bddOn_of_isSch h) (by simp +contextual)) (· ∘ z))
  · exact Fn.mem_null.2 (Fn.mem_null.1 m ∘ z)

end ArtinAllFields.Zeta.DualThetaLift.RationalPointClass
