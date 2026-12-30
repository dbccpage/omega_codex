import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.LociLemmas.OneStep
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.LociLemmas.FlagTraceRelations
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.LociLemmas
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing Ideal.Quotient
set_option linter.unusedSectionVars false
variable {p n : ℕ} [Fact p.Prime] {O R B : Type} [CommRing O] [IsScal p O] {D : Setting p} {S : D.K.Lev} [CommRing R] [CommRing B] [Algebra O B]
  {W W' : WildPrime D.K → ℕ → Option ℤ} {Z Z' : WildPrime D.K → Set ℕ} {v : WildPrime D.K} {j : Fin n} {𝔶 𝔭 : Ideal (𝒰 O D.K n)}
open ArtinAllFields.Gal.Count (pos out_iff pos_inj pos_le)
open TrivSqZeroExt (fst snd inr)
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 600000
variable {k b : ℕ} {A : D.Cls}

theorem path (P : CharacterOrdering D n → Prop) (one : P 1) (step : ∀ (σ : CharacterOrdering D n) (v) (j : Fin n), (σ.blk b).IsStep v j → P (σ * .step v j) → P σ) (σ : CharacterOrdering D n)
    (H : ∀ v i l, i < l → (σ v).symm l < (σ v).symm i → v ∈ DistinguishedWildPrimes D ∧ ((RankInduction₂.blk D b).wt v l.1 = none ∨ (RankInduction₂.blk D b).wt v i.1 = none)) : P σ := by
  let I (σ : CharacterOrdering D n) : Set (WildPrime D.K × Fin (n + 1) × Fin (n + 1)) := {a | a.2.1 < a.2.2 ∧ (σ a.1).symm a.2.2 < (σ a.1).symm a.2.1}
  induction σ using (InvImage.wf I wellFounded_lt).induction with | _ σ ih
  by_cases! h : ∀ v (j : Fin n), σ v j.castSucc < σ v j.succ
  · obtain rfl : σ = 1 := funext fun v => Equiv.ext fun i => (Fin.strictMono_iff_lt_succ.2 (h v)).apply_eq
    exact one
  obtain ⟨v, j, h⟩ := h
  have h := h.lt_of_ne ((σ v).injective.ne j.castSucc_lt_succ.ne')
  have e (u i) : ((σ * .step v j) u).symm i = (CharacterOrdering.step v j u).symm ((σ u).symm i) := rfl
  have le : I (σ * .step v j) ⊆ I σ := by
    rintro ⟨u, i, l⟩ ⟨a, c⟩
    refine ⟨a, ?_⟩
    obtain ⟨i, rfl⟩ := (σ u).surjective i
    obtain ⟨l, rfl⟩ := (σ u).surjective l
    simp only [e, Equiv.symm_apply_apply] at a c ⊢
    rcases ne_or_eq u v with ne | rfl; · rwa [step_ne ne] at c
    have : ¬ (i = j.castSucc ∧ l = j.succ) := by rintro ⟨rfl, rfl⟩; exact a.asymm h
    simp only [step_self, Equiv.symm_swap, Equiv.swap_apply_def, Fin.lt_def, Fin.ext_iff, apply_ite Fin.val, Fin.val_succ, Fin.val_castSucc] at c this
    split_ifs at c <;> omega
  have st := H v _ _ h (by simp)
  rw [← blk_apply, ← blk_apply] at st
  refine (step σ v j st (ih (σ * .step v j) ⟨le, fun l => ?_⟩ fun u i l a c => H u i l a (@le (u, i, l) ⟨a, c⟩).2))
  · have := (@l (v, _, _) ⟨h, by simp⟩).2
    simp only [e] at this
    simp [step_self, Fin.lt_def] at this

variable (D k) in
def σ₀ : CharacterOrdering D (k + k + 1) := fun v => if v ∈ DistinguishedWildPrimes D then Equiv.addLeft (⟨k + 1, by omega⟩ : Fin (k + k + 1 + 1)) else 1

theorem σ₀_val (h : v ∈ DistinguishedWildPrimes D) (i) : (σ₀ D k v i).1 = i.1 + (k + 1) ∨ (σ₀ D k v i).1 + (k + 1) = i.1 := by
  simp only [σ₀, if_pos h, Equiv.coe_addLeft, Fin.val_add_eq_ite]; split_ifs <;> omega
theorem σ₀_sq : σ₀ D k * σ₀ D k = 1 := funext fun v => Equiv.ext fun i => show σ₀ D k v (σ₀ D k v i) = i from
  if h : v ∈ DistinguishedWildPrimes D then by have := σ₀_val h i; have := σ₀_val h (σ₀ D k v i); omega else by simp [σ₀, h]
theorem swapParameters_eq_permuteCharacters : swapParameters O D (k + k + 1) = permuteCharacters O (σ₀ D k) := by
  have (v : WildPrime D.K) (i : Fin (k + k + 1 + 1)) : σ₀ D k v i = if v ∈ DistinguishedWildPrimes D then sh ((k + k + 1) / 2 + 1) i else i := by
    rw [σ₀, show (k + k + 1) / 2 = k by omega]; split_ifs <;> rfl
  simp only [swapParameters, permuteCharacters, Par.swap, this]

theorem diag_eq (σ : CharacterOrdering D n) : (σ.blk b).diag = cnd (σ.blk b).wt fun _ => .univ := rfl
theorem blk_one (h : b + 2 * D.b ≤ n) : (1 : CharacterOrdering D n).blk b = RankInduction₂.blk D b :=
  congrArg (cnd · fun _ => ∅) (funext₂ fun v i => dite_eq_iff'.2 ⟨fun _ => rfl, fun _ => (Option.eq_none_iff_forall_ne_some.2 fun _ e => by
    have := (FlaggedLoci.blk_wt.1 e).1.2; omega).symm⟩ : ((1 : CharacterOrdering D n).blk b).wt = (RankInduction₂.blk D b).wt)
theorem blk_σ₀ (h : b + 2 * D.b ≤ k) : (σ₀ D k).blk b = RankInduction₂.blk D (k + 1 + b) := by
  refine congrArg (cnd · fun _ => ∅) (funext₂ fun v i => Option.ext fun x => ?_ : ((σ₀ D k).blk b).wt = (RankInduction₂.blk D (k + 1 + b)).wt)
  simp only [CharacterOrdering.blk]
  split_ifs with l
  swap; · exact iff_of_false nofun fun e => by have := (FlaggedLoci.blk_wt.1 e).1.2; omega
  simp only [FlaggedLoci.blk_wt]
  constructor <;> rintro ⟨⟨m, a⟩, rfl⟩ <;> have := σ₀_val m ⟨i, l⟩ <;> simp only at this <;> exact ⟨⟨m, by omega⟩, congrArg _ (by omega)⟩

theorem hecke_diag {𝔷 : Ideal (𝒰 O D.K (k + k + 1))} (U : IsUnobstructed₃ 𝔷 S) (h : b + 2 * D.b ≤ k) :
    (hecke ((RankInduction₂.blk D b).diag.locus 𝔷 S)).comap (swapParameters O D _) = hecke ((RankInduction₂.blk D (k + 1 + b)).diag.locus 𝔷 S) := by
  rw [swapParameters_eq_permuteCharacters, ← blk_σ₀ h, ← blk_one (n := k + k + 1) (by omega)]
  obtain ⟨J, e, H⟩ : ∃ J : CharacterOrdering D (k + k + 1) → Ideal (𝕋 O D.K (k + k + 1)), (∀ σ, hecke ((CharacterOrdering.blk σ b).diag.locus 𝔷 S) = J σ) ∧
      ∀ (σ : CharacterOrdering D (k + k + 1)) (v) (j : Fin (k + k + 1)), (σ.blk b).IsStep v j → (J σ).comap (permuteCharacters O (.step v j)) = J (σ * .step v j) :=
    ⟨fun σ => hecke ((cnd (σ.blk b).wt fun _ => .univ).locus 𝔷 S), fun σ => by rw [diag_eq], fun σ v j h => (ok_ordered_block_weight U σ b).comap_step h (ok_ordered_block_weight U (σ * .step v j) b) (nxt σ b v j)⟩
  rw [e, e]
  refine path (b := b) (fun σ => (J 1).comap (permuteCharacters O σ) = J σ) (by rw [perm_one]; rfl) (fun σ v j h ih => Ideal.ext fun r => ?_) _ fun v i l a c => ?_
  · simpa only [Ideal.mem_comap, perm_mul, AlgHom.comp_apply, perm_inv (step_sq (v := v) (j := j))] using SetLike.ext_iff.1 (ih.trans (H σ v j h).symm) (permuteCharacters O (.step v j) r)
  rw [show (σ₀ D k v).symm = σ₀ D k v from congrFun (inv_eq_of_mul_eq_one_left σ₀_sq) v] at c
  have m : v ∈ DistinguishedWildPrimes D := by_contra fun m => a.asymm (by simpa [σ₀, m] using c)
  exact ⟨m, .inl (Option.eq_none_iff_forall_ne_some.2 fun _ e => by have := (FlaggedLoci.blk_wt.1 e).1.2; have := σ₀_val m i; have := σ₀_val m l; omega)⟩

theorem ok_block_weight (U : IsUnobstructed₃ 𝔶 S) (b) : Ok S (RankInduction₂.blk D b).wt 𝔶 := ⟨U, fun _ => U.at_of_std (b := b) ⟨fun _ _ _ => rfl, fun _ h => h.elim⟩⟩

theorem noeth_of_sheet (U : IsUnobstructed₃ 𝔶 S) {𝔠 : Cond D.K} (a : 𝔠.At 𝔶) (N : IsNoetherianRing (_ ⧸ hecke (Cond.locus {} 𝔶 S))) : IsNoetherianRing (_ ⧸ hecke (𝔠.locus 𝔶 S)) := by
  have e {r} (h : 𝔠.Eqn O (uS O D.K n).toLoc r) : mkₐ O (𝔠.ideal O (uS O D.K n).toLoc) r = 0 := eq_zero_iff_mem.2 h.mem
  exact FlaggedLoci.noeth (Ideal.comap_mono (locus_mono (𝔠 := cnd (fun _ _ => none) fun _ => ∅) ((ideal_le.2 ⟨e .w, fun v g i k o => e (.tri v g i k o), fun v g i => sub_eq_zero.1 (e (.chr v g i)),
    fun v g j h => e (.tors v g j h), by simp, by simp [Across]⟩).trans (ker_mk (O := O) _).le) le_rfl U U ⟨by simp [cnd], fun _ h => h.elim⟩ a)) N

theorem distant_up {J : Ideal (𝕋 O D.K n)} {Y} [N : IsNoetherianRing (_ ⧸ hecke Y)] (q : Nice Y 𝔭 𝔶) (hp : (p : 𝒰 O D.K n) ∉ 𝔭) {π : CharacterOrdering D n} (sq : π * π = 1)
    (l : J ≤ (hecke 𝔭).comap (permuteCharacters O π)) {ι : Type} [Fintype ι] (d : ι → _) (t : ∀ i, d i ∈ Tan (mkₐ O 𝔭) Y)
    (H : ∀ (a : ι → _ ⧸ 𝔭) (φ : 𝒰 O D.K n →ₐ[O] DualNumber (_ ⧸ 𝔭)), (∀ r, (φ r).fst = mkₐ O 𝔭 r) → (∀ r, (φ r).snd = ∑ i, a i * d i r) → Y ≤ RingHom.ker φ →
      (∀ r ∈ J, φ (data O _ n (permuteCharacters O π r)) = 0) → ∀ i, a i = 0) : Distant J ((hecke Y).comap (permuteCharacters O π)) ((hecke 𝔭).comap (permuteCharacters O π)) (Fintype.card ι) := by
  have := q.prime
  have := FlaggedLoci.local_mk (O := O) 𝔭
  have : IsNoetherianRing (_ ⧸ (hecke Y).comap (permuteCharacters O π)) := isNoetherianRing_of_surjective (_ ⧸ hecke Y) _ (Ideal.quotientMap _ (permuteCharacters O π).toRingHom
    fun r m => show permuteCharacters O π (permuteCharacters O π r) ∈ hecke Y by rwa [perm_inv sq]) (Ideal.quotientMap_surjective fun r => ⟨_, perm_inv sq r⟩)
  refine distant_of (f := (mkₐ O 𝔭).comp ((data O _ n).comp (permuteCharacters O π))) (fun _ => eq_zero_iff_mem) (p_ne hp) l (Ideal.comap_mono (Ideal.comap_mono q.ge))
    (fun i => d i ∘ₗ ((data O _ n).comp (permuteCharacters O π)).toLinearMap) (fun i => ⟨(SerAux.tan_comp (t i) _).1, fun r m => (t i).2 _ m⟩) fun a z => ?_
  have T := sum_mem (t := .univ) fun i _ => Submodule.smul_mem _ (a i) (t i)
  obtain ⟨φ, -, x, y⟩ := FlaggedLoci.exists_dual T
  have y' (r) : (φ r).snd = ∑ i, a i * d i r := (y r).trans (LinearMap.sum_apply ..)
  exact H a φ x y' (fun r m => TrivSqZeroExt.ext ((x r).trans (eq_zero_iff_mem.2 (q.ge m))) ((y r).trans (T.2 r m)))
    fun r m => TrivSqZeroExt.ext ((x _).trans (eq_zero_iff_mem.2 (l m))) ((y' _).trans (z r m))

section
variable [IsDomain B] {f : 𝒰 O D.K n →ₐ[O] B} {φ : 𝒰 O D.K n →ₐ[O] DualNumber B} (kf : RingHom.ker f = 𝔭) (x : ∀ r, (φ r).fst = f r)
include kf x
theorem reg_dual {r} (h : r ∉ 𝔭) : IsRegular (φ r) := isLeftRegular_iff_isRegular.1 fun a b e => by
  have n : f r ≠ 0 := fun e => h (kf.le e)
  have : a.fst = b.fst := by simpa [x, n] using congrArg fst e
  exact TrivSqZeroExt.ext this (by simpa [x, n, this] using congrArg snd e)

variable [IsCNL B] [L : IsLocalHom f] (y : IsBase A 𝔶) (K : Ok S W 𝔶) (l : (cnd W' Z').all O n S ≤ RingHom.ker φ)
include y K l
theorem ident_dual (le : 𝔭 ≤ 𝔶) (t : ∀ j, (uS O D.K n).t j ∉ 𝔭) {π : CharacterOrdering D n} (z : ∀ r ∈ hecke ((cnd W fun _ => ∅).locus 𝔶 S), φ (data O _ n (permuteCharacters O π r)) = 0) (v : WildPrime D.K) :
    Ident (up v.1) (fun g => ((uS O D.K n).c v g).y.map φ) fun g i => φ ((uS O D.K n).δ v g (π v i)) • 1 :=
  have := FlaggedLoci.isCNL_dualNumber (B := B)
  have : IsLocalHom φ := ⟨fun r u => L.1 r (x r ▸ TrivSqZeroExt.isUnit_iff_isUnit_fst.1 u)⟩
  ident_of y φ l (fun u n => reg_dual kf x (mt (@le u) n)) (fun j => reg_dual kf x (t j)) (K.U.nice (K.a _)) z v

theorem coll_zero (C : IsCol S W' (NonCollisionIndices v j) v j 𝔶 𝔭) (z : ∀ r ∈ hecke ((cnd W fun _ => ∅).locus 𝔶 S), φ (data O _ n (permuteCharacters O (.step v j) r)) = 0)
    (o : (φ (DD O v j ((bas v).g 0))).snd = 0) (g) : φ (DD O v j g) = 0 := by
  have s := sat_of l
  have sw : (CharacterOrdering.step v j : CharacterOrdering D n) v = Equiv.swap (ea v j) (ec v j) := by rcases edge v j with h | h <;> simp only [h, step_self, Equiv.swap_comm]
  have := (ident_dual kf x y K l C.le C.t z v).coll (s.tri v) (i := ea v j) (k := ec v j) (fb v) (by unfold pos ea ec; split_ifs <;> simp; omega)
    (by simp [sw, s.chr]) (by simp [sw, s.chr]) (fun i m a c ne => by
      rw [Matrix.map_apply, s.chr, sw, Equiv.swap_apply_of_ne_of_ne a c, ← map_sub]
      refine reg_dual kf x fun h => ?_
      have := (C.sep v m i ne.symm h).2.2
      rcases edge v j with h | h <;> simp [← h.1, ← h.2, a, c] at this) g ((bas v).g 0)
  simp only [Matrix.map_apply, s.chr, ← map_sub] at this
  exact (reg_dual kf x (C.ent fun h => h ⟨rfl, rfl⟩)).right.mul_right_eq_zero_iff.1
    (this.trans (mul_eq_zero_of_left (TrivSqZeroExt.ext ((x _).trans (kf.ge (dd_mem_of_extra_le C.ex _))) o) _))
end

theorem Ok.distant_col (K : Ok S W 𝔶) (K' : Ok S W' 𝔶) (y : IsBase A 𝔶) (st : v ∈ DistinguishedWildPrimes D ∧ (W v j = none ∨ W v (j + 1) = none)) (nx : AdjacentCollision W W' v j)
    (_ : IsNoetherianRing (_ ⧸ hecke ((cnd W' fun _ => ∅).locus 𝔶 S))) : Distant (hecke ((cnd W fun _ => ∅).locus 𝔶 S))
    ((hecke ((cnd W' fun _ => ∅).locus 𝔶 S)).comap (permuteCharacters O (.step v j))) (hecke (col S W (NonCollisionIndices v j) v j 𝔶)) (v.1.place.locDeg D.K.G) := by
  have C := K'.isCol (Z := NonCollisionIndices v j) (nx.st st) fun _ => le_rfl
  have N := (K.col_nice (Z := NonCollisionIndices v j) st (fun _ => le_rfl) fun _ => Set.empty_subset _).1
  have N' := (K'.col_nice (Z := NonCollisionIndices v j) (nx.st st) (fun _ => le_rfl) fun _ => Set.empty_subset _).1
  rw [nx.col_le.antisymm nx.symm.col_le] at C N'
  generalize col S W (NonCollisionIndices v j) v j 𝔶 = 𝔭 at *
  have := C.prime
  have := isCNL_quotient_of_nice C.toNice
  have := FlaggedLoci.local_mk (O := O) 𝔭
  have e : (hecke 𝔭).comap (permuteCharacters O (.step v j)) = hecke 𝔭 := Ideal.ext fun r => by
    rw [Ideal.mem_comap, ← sub_add_cancel (permuteCharacters O _ r) r, Ideal.add_mem_iff_right _ (perm_sub C.ex r)]
  choose d t h using K'.tan_edge N' C.char (nx.st st).2
  rw [← e, ← Fintype.card_fin (v.1.place.locDeg D.K.G)]
  refine distant_up N' C.char step_sq ((Ideal.comap_mono N.ge).trans e.ge) (fun i : Fin _ => d i.succ) (fun _ => t _) fun a φ x s l z i => ?_
  have := congrArg snd (coll_zero (ker_mk _) x y K ((K.U.nice (K'.a _)).ge.trans l) C z
    ((s _).trans (Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ((h _ _).2 i.succ_ne_zero))) ((bas v).g i.succ))
  rw [s, DD, Fintype.sum_eq_single i fun m n => mul_eq_zero_of_right _ ((h _ _).2 (mt Fin.succ_inj.1 n))] at this
  exact (mul_eq_zero.1 this).resolve_right fun e => (h _ _).1 e rfl

theorem exists_normal_form [IsDomain B] [IsCNL B] {f : 𝒰 O D.K n →ₐ[O] B} [IsLocalHom f] (K : Ok S W 𝔶) (kf : RingHom.ker f = (cnd W Z).locus 𝔶 S) {d}
    (t : d ∈ Tan f ((cnd W fun _ => ∅).locus 𝔶 S)) : ∃ c ≠ 0, ∃ φ : 𝒰 O D.K n →ₐ[O] DualNumber B, (∀ r, (φ r).fst = f r) ∧ (cnd W fun _ => ∅).all O n S ≤ RingHom.ker φ ∧
    (∀ r, (φ (data O _ n r)).snd = c * d (data O _ n r)) ∧ ∀ (v : WildPrime D.K) i k, pos (up v.1) i < pos (up v.1) k → φ (((uS O D.K n).c v (fb v)).y i k) = .inl (f (((uS O D.K n).c v (fb v)).y i k)) := by
  have := Fintype.ofFinite (WildPrime D.K)
  have := FlaggedLoci.isCNL_dualNumber (B := B)
  have s := sat_of ((K.U.nice (K.a Z)).ge.trans kf.ge)
  obtain ⟨c, c0, dv⟩ : ∃ c ≠ 0, ∀ a : {a : WildPrime D.K × Fin (n + 1) × Fin (n + 1) // a.2.1 ≠ a.2.2}, f ((uS O D.K n).δ a.1.1 (fb _) a.1.2.1 - (uS O D.K n).δ a.1.1 (fb _) a.1.2.2) ∣ c := by
    have H {ι : Type} [Fintype ι] (x : ι → B) (h : ∀ i, x i ≠ 0) : ∃ c ≠ 0, ∀ i, x i ∣ c :=
      ⟨∏ i, x i, Finset.prod_ne_zero_iff.2 fun i _ => h i, fun a => Finset.dvd_prod_of_mem x (Finset.mem_univ a)⟩
    exact H _ fun a e => a.2 (K.sep Z _ (kf.le e))
  choose N T H using fun v => sylvester (s.tri v (fb v)) (c := c) (fun i k h => by simpa [s.chr] using dv ⟨(v, i, k), h⟩) (((uS O D.K n).c v (fb v)).y.map d) n
  have t' := Submodule.smul_mem _ (c ^ n) t
  obtain ⟨φ, _, x, e⟩ := FlaggedLoci.exists_dual t'
  have l : (cnd W fun _ => ∅).all O n S ≤ RingHom.ker φ := (K.U.nice (K.a _)).ge.trans fun r m =>
    TrivSqZeroExt.ext ((x r).trans (kf.ge (K.mono (fun _ => Set.empty_subset _) m))) ((e r).trans (t'.2 r m))
  have ti {u} {M : Mat n B} (h : M ∈ tri n B u) : M.map inr ∈ tri n (DualNumber B) u := fun i k o => congrArg inr (h i k o)
  have tr (v g) := add_mem ((sat_of l).tri v g) (ti (sub_mem (mul_tri (s.tri v g) (T v)).1 (mul_tri (T v) (s.tri v g)).1))
  obtain ⟨ψ, l', a, b, h⟩ := exists_frame (W' := W) (Z' := fun _ => ∅) φ l (fun j _ => (reg_dual kf x (K.t Z j)).left.mul_left_eq_zero_iff.1) 1
    (fun v g => ((uS O D.K n).c v g).y.map φ + (((uS O D.K n).c v g).y.map f * N v - N v * ((uS O D.K n).c v g).y.map f).map inr)
    (le_maximalIdeal (RingHom.ker_ne_top (TrivSqZeroExt.fstHom B B B))) (fun v => ⟨(N v).map inr, fun _ _ => rfl, fun g => by
      rw [triangularAlgebraMul_eq_mul_of_triangular _ ((sat_of l).tri v g) (add_mem one_tri (ti (T v))), triangularAlgebraMul_eq_mul_of_triangular _ (add_mem one_tri (ti (T v))) (tr v g), mul_one_add, one_add_mul]
      ext i k <;> simp [Matrix.mul_apply, TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum, x, add_assoc, mul_comm]⟩) tr
    (fun v g i => by simp [(mul_tri (s.tri v g) (T v)).2, (mul_tri (T v) (s.tri v g)).2, mul_comm, (sat_of l).chr]) (fun _ _ => rfl) (by simp [Across])
  refine ⟨c ^ n, pow_ne_zero _ c0, ψ, fun r => ((RingHom.sub_mem_ker_iff _).1 (a r)).symm.trans (x r), l', fun r => by rw [b, perm_one, e]; rfl, fun v i k o => ?_⟩
  rw [h]
  exact TrivSqZeroExt.ext (by simp [x]) (by simpa [e] using H v i k o (by have := pos_le (up v.1) k; omega))

section
variable {𝔶 : Ideal (𝒰 O D.K (k + k + 1))} (y : IsBase A 𝔶) (K : Ok S W 𝔶) (K' : Ok S W' 𝔶)
include y K K'

theorem split_zero [IsDomain B] [IsCNL B] {f : 𝒰 O D.K (k + k + 1) →ₐ[O] B} [IsLocalHom f] {φ : 𝒰 O D.K (k + k + 1) →ₐ[O] DualNumber B} (kf : RingHom.ker f = (cnd W' Z).locus 𝔶 S)
    (x : ∀ r, (φ r).fst = f r) (l : (cnd W' Z').all O _ S ≤ RingHom.ker φ) (z : ∀ r ∈ hecke ((cnd W fun _ => ∅).locus 𝔶 S), φ (data O _ _ (permuteCharacters O (σ₀ D k) r)) = 0) (m : v ∈ DistinguishedWildPrimes D) :
    (∀ i l, pos (up v.1) i < k + 1 → k + 1 ≤ pos (up v.1) l → φ (((uS O D.K _).c v (fb v)).y i l) = 0) →
    ∀ g i l, pos (up v.1) i < k + 1 → k + 1 ≤ pos (up v.1) l → φ (((uS O D.K _).c v g).y i l) = 0 :=
  (ident_dual kf x y K l (K.U.nice (K'.a Z)).le (K'.t Z) z v).split ((sat_of l).tri v) (fb v) fun i c h => by
    rw [Matrix.map_apply, (sat_of l).chr, ← map_sub]
    exact reg_dual kf x fun e => by have := K'.sep Z v e; have := σ₀_val m i; unfold pos at h; split_ifs at h <;> omega

omit y K K' in
theorem across_half {u z} {i l : Fin (k + k + 1 + 1)} (m : k ∈ z) (a : pos u i < k + 1) (b : k + 1 ≤ pos u l) : Across z i l := ⟨k, m, by unfold pos at a b; split_ifs at a b <;> omega⟩

theorem distant_half (_ : IsNoetherianRing (_ ⧸ hecke ((cnd W' fun _ => ∅).locus 𝔶 S))) (Z : WildPrime D.K → Set ℕ) (hZ : ∀ v ∈ DistinguishedWildPrimes D, k ∈ Z v)
    (e : (hecke ((cnd W Z).locus 𝔶 S)).comap (swapParameters O D _) = hecke ((cnd W' Z).locus 𝔶 S)) : Distant (hecke ((cnd W fun _ => ∅).locus 𝔶 S))
    ((hecke ((cnd W' fun _ => ∅).locus 𝔶 S)).comap (swapParameters O D _)) (hecke ((cnd W Z).locus 𝔶 S)) ((k + 1) ^ 2 * ∑ᶠ v ∈ DistinguishedWildPrimes D, v.1.place.locDeg D.K.G) := by
  have := Fintype.ofFinite (DistinguishedWildPrimes D)
  have N := K'.nice (Z' := Z) fun _ => Set.empty_subset _
  have Q := K.U.nice (K'.a Z)
  generalize h𝔭 : (cnd W' Z).locus 𝔶 S = 𝔭 at e N Q
  have := N.prime
  have := isCNL_quotient_of_nice Q
  have := FlaggedLoci.local_mk (O := O) 𝔭
  have l0 := Q.ge.trans (ker_mk (O := O) 𝔭).ge
  have e : (hecke 𝔭).comap (permuteCharacters O (σ₀ D k)) = hecke ((cnd W Z).locus 𝔶 S) := by rw [← e]; ext; simp only [Ideal.mem_comap, swapParameters_eq_permuteCharacters, perm_inv σ₀_sq]
  choose ρ _ hρ cρ _ using exists_rep _ l0
  have cd (u) : (seg (k + k + 1) u 0 (k + 1)).card = k + 1 := (Finset.card_bij (t := .range (k + 1)) (fun i _ => pos u i) (by simp) (fun _ _ _ _ => (pos_inj u).1) fun a h => by
    rw [Finset.mem_range] at h
    obtain ⟨i, rfl⟩ := Count.exists_pos (n := k + k + 1) u (a := a) (by omega)
    exact ⟨i, mem_seg.2 ⟨by omega, h⟩, rfl⟩).trans (Finset.card_range _)
  choose z li cont mul z0 sup using fun v : WildPrime D.K => exists_block (p_mem (mkₐ O 𝔭)) v.2 (fb v) (ρ v) (cρ v) (seg _ (up v.1) 0 (k + 1))
    (fun g i a l b => by rw [mem_seg] at a b; rw [hρ, low ((sat_of l0).tri v g) i l]) (m := (k + 1) ^ 2 * v.1.place.locDeg D.K.G)
    (by rw [Finset.card_compl, cd, Fintype.card_fin, show k + k + 1 + 1 - (k + 1) = k + 1 by omega]; ring)
  simp only [mem_seg, zero_le, true_and, not_lt, hρ] at li sup mul
  choose d t s s0 h o using fun v a => K'.tan_y N (z v a) (cont v a) (mul v a) fun g i l h => by
    have := sup v a g i l h
    exact ⟨by rintro rfl; omega, by rw [out_iff]; omega, by simp [Across]⟩
  rw [swapParameters_eq_permuteCharacters, ← e, show (k + 1) ^ 2 * ∑ᶠ v ∈ DistinguishedWildPrimes D, v.1.place.locDeg D.K.G = Fintype.card (Σ v : DistinguishedWildPrimes D, Fin ((k + 1) ^ 2 * v.1.1.place.locDeg D.K.G)) by
    rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype, Finset.mul_sum]; simp]
  refine distant_up N (h𝔭 ▸ K'.char Z) σ₀_sq ((Ideal.comap_mono (K.mono fun _ => Set.empty_subset _)).trans e.ge) (fun a => d a.1 a.2) (fun _ => t _ _) fun a φ x sn l k0 ⟨v, c⟩ => ?_
  have E (g i l) : (φ (((uS O D.K _).c v g).y i l)).snd = ∑ c, a ⟨v, c⟩ * s v c * z v c g i l := by
    rw [sn, Fintype.sum_sigma, Fintype.sum_eq_single v fun u n => Finset.sum_eq_zero fun c _ => mul_eq_zero_of_right _ (o u c v (Subtype.coe_ne_coe.2 n.symm) g i l)]
    simp only [h, mul_assoc]
  refine (mul_eq_zero.1 (li v (fun c => a ⟨v, c⟩ * s v c) (fun g i hi m hm => (E g i m).symm.trans ((congrArg snd ?_).trans TrivSqZeroExt.snd_zero)) c)).resolve_right (s0 _ _)
  exact split_zero y K K' ((ker_mk 𝔭).trans h𝔭.symm) x ((K.U.nice (K'.a _)).ge.trans l) k0 v.2
    (fun i l a b => TrivSqZeroExt.ext ((x _).trans ((sat_of l0).cut _ _ _ _ (across_half (hZ v v.2) a b))) (by simp [E, z0])) g i m hi hm

theorem tan_split [IsDomain B] [IsCNL B] {f : 𝒰 O D.K (k + k + 1) →ₐ[O] B} [IsLocalHom f] (kf : RingHom.ker f = (cnd W' fun v => {i | v ∈ DistinguishedWildPrimes D ∧ i = k}).locus 𝔶 S) {d}
    (t : d ∈ Tan f ((cnd W' fun _ => ∅).locus 𝔶 S)) (z : ∀ r ∈ (hecke ((cnd W fun _ => ∅).locus 𝔶 S)).comap (swapParameters O D _), f (data O _ _ r) = 0 ∧ d (data O _ _ r) = 0)
    {r} (m : f (data O _ _ r) = 0) : d (data O _ _ r) = 0 := by
  obtain ⟨c, c0, φ, x, l, e, o⟩ := exists_normal_form K' kf t
  have N := K.U.nice (K'.a fun v => {i | v ∈ DistinguishedWildPrimes D ∧ i = k})
  have s := sat_of l
  have l' : (cnd W' fun v => {i | v ∈ DistinguishedWildPrimes D ∧ i = k}).all O _ S ≤ RingHom.ker φ := sup_le (le_sup_left.trans l) <| ideal_le.2 ⟨s.w, s.tri, s.chr, s.tors, s.wt, fun v g i j ⟨_, ⟨m, q⟩, a⟩ => by
    obtain h | h : pos (up v.1) j < pos (up v.1) i ∨ pos (up v.1) i < k + 1 ∧ k + 1 ≤ pos (up v.1) j := by unfold pos; split_ifs <;> omega
    · exact low (s.tri v g) i j
    refine split_zero y K K' kf x l (fun r m => ?_) m (fun i j a b => ?_) g i j h.1 h.2
    · have := z (permuteCharacters O (σ₀ D k) r) (by rwa [Ideal.mem_comap, swapParameters_eq_permuteCharacters, perm_inv σ₀_sq])
      ext <;> simp [x, e, this]
    · rw [o v i j (by omega), (sat_of (N.ge.trans kf.ge)).cut v _ i j (across_half ⟨m, rfl⟩ a b)]; rfl⟩
  obtain ⟨u, n, m⟩ := (mem_sat N.prime).1 ((K.U.sat_eq (K'.a _) (K'.nice fun _ => le_rfl)).ge (kf.le m))
  simpa [e, c0] using congrArg snd ((reg_dual kf x n).left.mul_left_eq_zero_iff.1 ((map_mul φ _ _).symm.trans (l' m)))
end

end ArtinAllFields.EF.RankInduction₂.LociLemmas
