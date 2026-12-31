import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.AllFields.Monodromy.PointsAndMoments
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPoint
noncomputable section
namespace ArtinAllFields.Fld.Lev
open ArtinSoluble Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T : F.Lev} {S' : F'.Lev} {N : ℕ} {O R R' : Type}
  [CommRing O] [PComplete p O] [CommRing R] [CommRing R']

variable (S) in
def IsFn (f : F.G → ℤ_[p]) : Prop := ∃ c : C(S.LevelClassGroup, ℤ_[p]), f = c ∘ S.toCl
theorem comp_out (c : S.LevelClassGroup → ℤ_[p]) : (c ∘ S.toCl) ∘ S.out = c := funext fun a => congrArg c (S.toCl_out a)
theorem int_comp (μ : Iwasawa R S.LevelClassGroup) (c : S.LevelClassGroup → ℤ_[p]) : S.int μ (c ∘ S.toCl) = measureIntegral μ c := congrArg _ (comp_out c)
theorem IsFn.continuous {f} (h : S.IsFn f) : Continuous (f ∘ S.out) := by
  obtain ⟨c, rfl⟩ := h; rw [comp_out]; exact c.2
theorem IsFn.mul {f f'} (h : S.IsFn f) (h' : S.IsFn f') : S.IsFn (f * f') := by
  obtain ⟨c, rfl⟩ := h; obtain ⟨c', rfl⟩ := h'; exact ⟨c * c', rfl⟩
theorem IsFn.add {f f'} (h : S.IsFn f) (h' : S.IsFn f') : S.IsFn (f + f') := by
  obtain ⟨c, rfl⟩ := h; obtain ⟨c', rfl⟩ := h'; exact ⟨c + c', rfl⟩
theorem IsFn.smul {f} (h : S.IsFn f) (a : ℤ_[p]) : S.IsFn (a • f) := by obtain ⟨c, rfl⟩ := h; exact ⟨a • c, rfl⟩
theorem isFn_one : S.IsFn 1 := ⟨1, rfl⟩
theorem isFn_of_invariant {f : F.G → ℤ_[p]} (hc : Continuous f) (h : ∀ g, ∀ k ∈ clKer F.G S.set, f (g * k) = f g) : S.IsFn f :=
  ⟨⟨Quot.lift f fun a b e => by rw [← h a _ (QuotientGroup.leftRel_apply.1 e), mul_inv_cancel_left], continuous_quot_lift _ hc⟩, rfl⟩
theorem isFn_dε : S.IsFn F.dε := isFn_of_invariant F.continuous_dε fun g k hk => by
  have e := F.ε_eq k
  rw [S.has_ε k hk, Units.val_one, left_eq_add] at e
  rw [F.dε_mul, (mul_eq_zero.1 e).resolve_left (Nat.cast_ne_zero.2 (pow_ne_zero _ (NeZero.ne p))), mul_zero, add_zero]
theorem isFn_of_mem {η} (h : η ∈ S.homs ℤ_[p]) : S.IsFn η :=
  isFn_of_invariant (S.mem_homs_padic.1 h).2.1 fun g k hk => by rw [h.1, h.2 k hk, add_zero]
theorem isFn_val {η} (h : η ∈ S.homs (ZMod p)) : S.IsFn fun g => (η g).val :=
  isFn_of_invariant ((continuous_of_discreteTopology (f := fun a : ZMod p => (a.val : ℤ_[p]))).comp (S.mem_homs_zmod.1 h).2.1)
    fun g k hk => by rw [h.1, h.2 k hk, add_zero]
theorem Sd.lower_toCl (le : S ≤ T) (g : F.G) : lower le (T.toCl g) = S.toCl g := congrArg S.toCl (Subtype.ext (by simp))
theorem Sd.p_dvd {a : ℤ_[p]} (h : PadicInt.toZMod a = 0) : (p : ℤ_[p]) ∣ a := by
  rwa [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
theorem IsFn.mono {f} (h : S.IsFn f) (le : S ≤ T) : T.IsFn f := by
  obtain ⟨c, rfl⟩ := h; exact ⟨c.comp (lower le).toContinuousMap, funext fun g => congrArg c (Sd.lower_toCl le g).symm⟩
section
variable [PComplete p R] [PComplete p R'] (μ ν : Iwasawa R S.LevelClassGroup)
theorem map_int {f} (h : S.IsFn f) (g : R →+* R') : g (S.int μ f) = S.int (mapCoeff _ g μ) f := map_moment μ h.continuous g
theorem int_lower {f} (h : S.IsFn f) (le : S ≤ T) (μ : Iwasawa R T.LevelClassGroup) : S.int (push R (lower le) μ) f = T.int μ f := by
  obtain ⟨c, rfl⟩ := h
  rw [int_comp, moment_push c.continuous, ← int_comp]
  exact congrArg _ (funext fun g => congrArg c (Sd.lower_toCl le g))
theorem apply_zetaMul {f} (h : S.IsFn f) (x : Pt ℤ_[p] S.LevelClassGroup R) : x (S.zetaMul f) = S.int (x.taylor S.zeta) f :=
  (map_int _ h x).trans (congrArg (S.int · f) (RingHom.congr_fun ((Pt.univ ℤ_[p] S.LevelClassGroup).taylor_map x) S.zeta).symm)
theorem int_one : S.int μ 1 = aug R _ μ := measureIntegral_one μ
theorem IsFn.int_add {f f'} (h : S.IsFn f) (h' : S.IsFn f') : S.int μ (f + f') = S.int μ f + S.int μ f' :=
  moment_add_right μ h.continuous h'.continuous
theorem IsFn.int_smul {f} (h : S.IsFn f) (c : ℤ_[p]) : S.int μ (c • f) = padicIntHom p R c * S.int μ f := moment_smul_right μ h.continuous c
theorem IsFn.p_dvd_int_sub {f f'} (h : S.IsFn f) (h' : S.IsFn f') (e : ∀ g, PadicInt.toZMod (f g) = PadicInt.toZMod (f' g)) :
    (p : R) ∣ S.int μ f - S.int μ f' := by
  rw [← map_natCast (padicIntHom p R)]
  exact dvd_moment_sub μ h.continuous h'.continuous fun a => Sd.p_dvd (by simp [e])
theorem IsFn.dvd_int_mul {ι : Type} [Fintype ι] {f} (hf : S.IsFn f) (u v : ι → F.G → ℤ_[p]) (c : ℕ) (hu : ∀ i, S.IsFn (u i) ∧ S.IsFn (v i))
    (h : ∀ a b, (c : ℤ_[p]) ∣ f (a * b) - ∑ i, u i a * v i b) : (c : R) ∣ S.int (μ * ν) f - ∑ i, S.int μ (u i) * S.int ν (v i) := by
  rw [← map_natCast (padicIntHom p R)]
  refine dvd_moment_mul_sub_sum μ ν hf.continuous (fun i => (hu i).1.continuous) (fun i => (hu i).2.continuous) fun a b => ?_
  obtain ⟨f, rfl⟩ := hf
  simpa only [Function.comp_apply, map_mul, toCl_out] using h (S.out a) (S.out b)
theorem IsFn.int_mul {ι : Type} [Fintype ι] {f} (hf : S.IsFn f) (u v : ι → F.G → ℤ_[p]) (hu : ∀ i, S.IsFn (u i) ∧ S.IsFn (v i))
    (h : ∀ a b, f (a * b) = ∑ i, u i a * v i b) : S.int (μ * ν) f = ∑ i, S.int μ (u i) * S.int ν (v i) := by
  simpa only [Nat.cast_zero, zero_dvd_iff, sub_eq_zero] using hf.dvd_int_mul μ ν u v 0 hu (by simp [h])
theorem int_dε_mul : S.int (μ * ν) F.dε = S.int μ F.dε * aug R _ ν + (aug R _ μ + F.q * S.int μ F.dε) * S.int ν F.dε := by
  rw [isFn_dε.int_mul μ ν ![F.dε, 1, (F.q : ℤ_[p]) • F.dε] ![1, F.dε, F.dε] (by simp [Fin.forall_fin_succ, isFn_dε, isFn_one, IsFn.smul])
    fun a b => by simp [Fin.sum_univ_succ, F.dε_mul, F.ε_eq, add_mul]]
  simp [Fin.sum_univ_succ, int_one, isFn_dε.int_smul μ, add_mul]
theorem der_mul {η} (h : η ∈ S.homs (ZMod p)) : (p : R) ∣ S.der (μ * ν) η - (S.der μ η * aug R _ ν + aug R _ μ * S.der ν η) := by
  have := (isFn_val h).dvd_int_mul μ ν ![fun g => (η g).val, 1] ![1, fun g => (η g).val] p
    (Fin.forall_fin_two.2 ⟨⟨isFn_val h, isFn_one⟩, isFn_one, isFn_val h⟩) fun a b => Sd.p_dvd (by simp [-ZMod.natCast_val, ZMod.natCast_zmod_val, h.1])
  rw [Fin.sum_univ_two] at this
  rw [← int_one, ← int_one]; exact this
theorem der_add {η η'} (h : η ∈ S.homs (ZMod p)) (h' : η' ∈ S.homs (ZMod p)) : (p : R) ∣ S.der μ (η + η') - (S.der μ η + S.der μ η') := by
  unfold der
  rw [← (isFn_val h).int_add μ (isFn_val h')]
  exact (isFn_val (add_mem h h')).p_dvd_int_sub μ ((isFn_val h).add (isFn_val h')) (by simp [-ZMod.natCast_val, ZMod.natCast_zmod_val])
theorem der_toZMod {η} (h : η ∈ S.homs ℤ_[p]) : (p : R) ∣ S.der μ (PadicInt.toZMod ∘ η) - S.int μ η :=
  (isFn_val (η := PadicInt.toZMod ∘ η) ⟨fun a b => by simp [h.1], fun g hg => by simp [h.2 g hg]⟩).p_dvd_int_sub μ (isFn_of_mem h)
    fun _ => (map_natCast _ _).trans (ZMod.natCast_zmod_val _)
end

theorem Sd.minor {ι : Type} (s : Set ι) (A B : ι → R) {𝔭 : Ideal R} (h1 : 𝔭.IsPrime) (h : ∀ a b, (∀ i ∈ s, a * A i + b * B i ∈ 𝔭) → a ∈ 𝔭 ∧ b ∈ 𝔭) :
    ∃ i ∈ s, ∃ j ∈ s, A i * B j - A j * B i ∉ 𝔭 := by
  by_contra! k
  refine h1.one_notMem (h 1 0 fun i hi => ?_).1
  simpa using (h (-B i) (A i) fun j hj => by convert k i hi j hj using 1; ring).2
theorem Sd.indep_of_le {ι : Type} (s : Set ι) (A B : ι → R) {𝔭 𝔮 : Ideal R} (h1 : 𝔭.IsPrime) [h2 : 𝔮.IsPrime] (le : 𝔮 ≤ 𝔭)
    (h : ∀ a b, (∀ i ∈ s, a * A i + b * B i ∈ 𝔭) → a ∈ 𝔭 ∧ b ∈ 𝔭) {a b} (k : ∀ i ∈ s, a * A i + b * B i ∈ 𝔮) : a ∈ 𝔮 ∧ b ∈ 𝔮 := by
  obtain ⟨i, hi, j, hj, m⟩ := Sd.minor s A B h1 h
  constructor <;> refine (h2.mem_or_mem ?_).resolve_right fun e => m (le e)
  · convert sub_mem (𝔮.mul_mem_left (B j) (k i hi)) (𝔮.mul_mem_left (B i) (k j hj)) using 1; ring
  · convert sub_mem (𝔮.mul_mem_left (A i) (k j hj)) (𝔮.mul_mem_left (A j) (k i hi)) using 1; ring
theorem Sd.smooth_of_le {ι : Type} (s : Set ι) (A B C : ι → R) {𝔭 𝔮 : Ideal R} (h1 : 𝔭.IsPrime) [𝔮.IsPrime] (le : 𝔮 ≤ 𝔭) (hC : ∀ i, ¬ IsUnit (C i) → C i ∈ 𝔮)
    (h : ∀ a b c, (∀ i ∈ s, a * A i + b * B i + c * C i ∈ 𝔭) → a ∈ 𝔭 ∧ b ∈ 𝔭) {a b c} (k : ∀ i ∈ s, a * A i + b * B i + c * C i ∈ 𝔮) : a ∈ 𝔮 ∧ b ∈ 𝔮 := by
  by_cases! u : ∃ i ∈ s, IsUnit (C i)
  · obtain ⟨o, ho, u⟩ := u
    obtain ⟨v, hv⟩ := u.exists_left_inv
    refine Sd.indep_of_le s (fun i => A i - v * C i * A o) (fun i => B i - v * C i * B o) h1 le
      (fun a b e => h a b (-v * (a * A o + b * B o)) fun i hi => by convert e i hi using 1; ring) fun i hi => ?_
    convert sub_mem (k i hi) (𝔮.mul_mem_left (v * C i) (k o ho)) using 1; linear_combination c * C i * hv
  · exact Sd.indep_of_le s A B h1 le (fun a b e => h a b 0 (by simpa using e)) fun i hi =>
      (𝔮.add_mem_iff_left (𝔮.mul_mem_left c (hC i (u i hi)))).1 (k i hi)
theorem IsLink.of_le {𝔭 𝔮 : Ideal S.Λ} (h : S.IsLink 𝔭) [𝔮.IsPrime] (le : 𝔮 ≤ 𝔭) (hp : (p : S.Λ) ∈ 𝔮) (h0 : S.zeta ∈ 𝔮) (h1 : S.zeta' ∈ 𝔮) :
    S.IsLink 𝔮 :=
  ⟨⟨‹_›, hp, fun w hw c => h.free w hw fun g hg => le (c g hg), h0⟩, h1, fun _ _ _ g k =>
    Sd.smooth_of_le (S.homs ℤ_[p]) S.zetaMul (fun η => S.zetaMul (F.dε * η)) (fun η => algebraMap ℤ_[p] S.Λ (η g)) h.prime le (fun η u => by
      obtain ⟨d, e⟩ := Ideal.mem_span_singleton.1 (PadicInt.maximalIdeal_eq_span_p.le (x := η g) fun v => u (v.map _))
      rw [e, map_mul, map_natCast]; exact 𝔮.mul_mem_right _ hp) (fun a b c => h.smooth a b c g) k⟩
theorem IsLink.exists_minor {𝔭 : Ideal S.Λ} (h : S.IsLink 𝔭) : ∃ η ∈ S.homs ℤ_[p], ∃ η' ∈ S.homs ℤ_[p],
    S.zetaMul η * S.zetaMul (F.dε * η') - S.zetaMul η' * S.zetaMul (F.dε * η) ∉ 𝔭 :=
  Sd.minor (S.homs ℤ_[p]) S.zetaMul (fun η => S.zetaMul (F.dε * η)) h.prime fun a b e => h.smooth a b 0 1 fun η hη => by
    rw [zero_mul, add_zero]; exact e η hη

namespace Sd
variable {Γ Δ : Type} [CommGroup Γ] [TopologicalSpace Γ] [CommGroup Δ] [TopologicalSpace Δ] {I : Ideal (Iwasawa O Γ)}
def ch (I : Ideal (Iwasawa O Γ)) : Γ →* (Iwasawa O Γ ⧸ I)ˣ := Pt.chr (Ideal.Quotient.mk I)
theorem character_eq_one_iff_sub_one_mem {a : Γ} : ch I a = 1 ↔ of O a - 1 ∈ I := Units.ext_iff.trans Ideal.Quotient.eq
theorem isClosed_ker [IsFiniteZpModule p Γ] (I : Ideal (Iwasawa O Γ)) : IsClosed ((ch I).ker : Set Γ) := by
  have : augIdeal O ((ch I).ker : Set Γ) ≤ I := augIdeal_le.2 fun _ => character_eq_one_iff_sub_one_mem.1
  rw [← augIdeal_topologicalClosure, Subgroup.closure_eq] at this
  exact isClosed_of_closure_subset fun a ha => character_eq_one_iff_sub_one_mem.2 (augIdeal_le.1 this a ha)
theorem push_mem_congr [IsFiniteZpModule p Γ] [IsFiniteZpModule p Δ] {φ ψ : Δ →ₜ* Γ} (h : ∀ a, ch I (φ a) = ch I (ψ a)) (μ) : push O φ μ ∈ I ↔ push O ψ μ ∈ I := by
  simp only [← Ideal.Quotient.eq_zero_iff_mem]
  exact (RingHom.congr_fun (Pt.pull_congr (Ideal.Quotient.mk I) h) μ).congr_left
theorem map_augIdeal (φ : Δ →ₜ* Γ) (s : Set Δ) : (augIdeal O s).map (push O φ) = augIdeal O (φ '' s) := by
  simp [augIdeal, Ideal.map_span, Set.image_image]
theorem mem_ratios {𝔰 : Ideal (S.𝔸 O N)} {i j μ} : μ ∈ S.ratios 𝔰 i j ↔ push O (S.glob i / S.glob j) (mapCoeff _ (padicIntHom p O) μ) ∈ 𝔰 := .rfl
theorem glob_div (i j : Fin N) (c) : (S.glob i / S.glob j) c = S.emb i (S.sec c) / S.emb j (S.sec c) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; rfl
theorem emb_apply (i j : Fin N) (a : S.H) : S.emb i a j = if j = i then a else 1 := Pi.mulSingle_apply i a j
theorem trunc_apply (t : S.Tor N) : S.trunc N t = Fin.snoc t 1 := rfl
end Sd

theorem HasSplitArtinAndInjectiveUnits.artin_section (h : S.HasSplitArtinAndInjectiveUnits) (c : S.LevelClassGroup) : S.art (S.sec c) = c := Classical.epsilon_spec h.split c
@[simp] theorem trunc_emb (i : Fin N) (a : S.H) : S.trunc N (S.emb i a) = S.emb i.castSucc a := funext fun j => by
  induction j using Fin.lastCases <;> simp [Sd.trunc_apply, Sd.emb_apply, (Fin.castSucc_lt_last i).ne']
@[simp] theorem torMap_emb (f : S'.H →ₜ* S.H) (i : Fin N) (a : S'.H) : torMap N f (S'.emb i a) = S.emb i (f a) := funext fun j => by
  change f (S'.emb i a j) = _
  rw [Sd.emb_apply, Sd.emb_apply, apply_ite f, map_one]
@[simp] theorem toTor_self : S.toTor S N le_rfl = .id _ := by rw [toTor, levelNormHom_self]; rfl
theorem p_mem_eis : (p : S.𝔸 O N) ∈ S.eis O N := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
theorem IU_le_eis_ideal (i : Fin N) : S.GlobalCharacterIdeal O i ≤ S.eis O N := le_sup_of_le_right (le_iSup _ i)
theorem IU_le_ker_iff {x : Pt O (S.Tor N) R} {i} : S.GlobalCharacterIdeal O i ≤ RingHom.ker x ↔ ∀ a ∈ S.U, x.chr (S.emb i a) = 1 :=
  x.augIdeal_le_ker.trans Set.forall_mem_image
theorem eis_succ : S.eis O (N + 1) = (S.eis O N).map (push O (S.trunc N)) ⊔ S.GlobalCharacterIdeal O (Fin.last N) := by
  simp only [eis, GlobalCharacterIdeal, Ideal.map_sup, Ideal.map_iSup, Sd.map_augIdeal, Set.image_image, trunc_emb, Ideal.map_span, Set.image_singleton, map_natCast]
  exact eq_of_forall_ge_iff fun J => by simp only [sup_le_iff, iSup_le_iff, Fin.forall_fin_succ', and_assoc]
theorem eis_le_iff {I : Ideal (S.𝔸 O N)} : S.eis O N ≤ I ↔ (p : S.𝔸 O N) ∈ I ∧ ∀ i, ∀ a ∈ S.U, of O (S.emb i a) - 1 ∈ I := by
  simp only [eis, GlobalCharacterIdeal, sup_le_iff, iSup_le_iff, Ideal.span_singleton_le_iff_mem, augIdeal_le, Set.forall_mem_image, SetLike.mem_coe]
theorem eis_fg : (S.eis O N).FG := Submodule.FG.sup (Submodule.fg_span_singleton _) (Submodule.fg_iSup _ fun _ => augIdeal_fg _)
theorem eis_le_comap {f : S'.H →ₜ* S.H} {c : S'.LevelClassGroup →ₜ* S.LevelClassGroup} (e : ∀ a, S.art (f a) = c (S'.art a)) {I : Ideal (S.𝔸 O N)} (h : S.eis O N ≤ I) :
    S'.eis O N ≤ I.comap (push O (torMap N f)) := by
  simp only [eis_le_iff, Ideal.mem_comap, map_natCast, map_sub, map_one, push_of, torMap_emb, mem_U] at h ⊢
  exact ⟨h.1, fun i a ha => h.2 i _ (by rw [e, ha, map_one])⟩
theorem ratios_comap (hU : S.HasSplitArtinAndInjectiveUnits) (hU' : S'.HasSplitArtinAndInjectiveUnits) {f : S'.H →ₜ* S.H} {c : S'.LevelClassGroup →ₜ* S.LevelClassGroup} (e : ∀ a, S.art (f a) = c (S'.art a)) {I : Ideal (S.𝔸 O N)}
    (h : S.eis O N ≤ I) : S'.ratios (I.comap (push O (torMap N f))) = fun i j => (S.ratios I i j).comap (push ℤ_[p] c) := by
  have k (i a) : Sd.ch I (S.emb i (f (S'.sec a))) = Sd.ch I (S.emb i (S.sec (c a))) := by
    rw [← div_eq_one, ← map_div, ← map_div, Sd.character_eq_one_iff_sub_one_mem]
    exact (eis_le_iff.1 h).2 i _ (by rw [mem_U, map_div, e, hU.artin_section, hU'.artin_section, div_self'])
  ext i j μ
  rw [Sd.mem_ratios, Ideal.mem_comap, Ideal.mem_comap, Sd.mem_ratios, ← push_mapCoeff, push_push, push_push]
  exact Sd.push_mem_congr (fun a => by simp only [ContinuousMonoidHom.comp_toFun, Sd.glob_div, map_div, torMap_emb, k]) _
theorem ratios_trunc (𝔰 : Ideal (S.𝔸 O (N + 1))) (i j) :
    S.ratios (𝔰.comap (push O (S.trunc N))) i j = S.ratios 𝔰 i.castSucc j.castSucc := by
  ext μ
  rw [Sd.mem_ratios, Ideal.mem_comap, Sd.mem_ratios, push_push]
  exact Sd.push_mem_congr (fun a => by simp only [ContinuousMonoidHom.comp_toFun, Sd.glob_div, map_div, trunc_emb]) _
theorem IsSeedPt.trunc {𝔰 : Ideal (S.𝔸 O (N + 1))} (h : S.IsSeedPt 𝔰) : S.IsSeedPt (𝔰.comap (push O (S.trunc N))) := by
  refine ⟨h.prime.comap _, Ideal.map_le_iff_le_comap.1 (le_sup_left.trans (eis_succ.ge.trans h.eis_le)), fun j hj => ?_⟩
  obtain ⟨i, lt, l, u⟩ := h.seed j.castSucc hj
  obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt lt)
  exact ⟨i, lt, by rwa [ratios_trunc], fun k hk z => Fin.castSucc_inj.1 (u k.castSucc hk (by rwa [ratios_trunc] at z))⟩
theorem IsRegularPt.trunc {𝔰 : Ideal (S.𝔸 O (N + 1))} (h : S.IsRegularPt 𝔰) : S.IsRegularPt (𝔰.comap (push O (S.trunc N))) := by
  rintro I ⟨r, r0, rN, e⟩ le u v
  refine Finset.map_injective Fin.castSuccEmb (h (fun v => (I v).map Fin.castSuccEmb) ⟨r, r0, by omega, fun v => (Finset.card_map _).trans (e v)⟩ ?_ u v)
  have k (a) : S.trunc N (S.torusElementOfFamily I a) = S.torusElementOfFamily (fun v => (I v).map Fin.castSuccEmb) a := funext fun j => by
    induction j using Fin.lastCases <;> simp [Sd.trunc_apply, torusElementOfFamily]
  simpa only [famIdeal, Sd.map_augIdeal, Set.image_image, k] using Ideal.map_le_iff_le_comap.2 le

variable (S) in
def linkIdeal (𝔰 : Ideal (S.𝔸 O N)) : Ideal (S.𝔸 O N) :=
  ⨆ (i) (j) (_ : i < j) (_ : S.zeta ∈ S.ratios 𝔰 i j), (Ideal.span {S.zeta, S.zeta'}).map ((Pt.univ O (S.Tor N)).pull (S.glob i / S.glob j)).zp
theorem IsSeedPt.iff_of_le {𝔰 𝔱 : Ideal (S.𝔸 O N)} (h : S.IsSeedPt 𝔰) [𝔱.IsPrime] (le : 𝔱 ≤ 𝔰) :
    S.IsSeedPt 𝔱 ↔ S.eis O N ⊔ S.linkIdeal 𝔰 ≤ 𝔱 := by
  have m (i j) : S.ratios 𝔱 i j ≤ S.ratios 𝔰 i j := Ideal.comap_mono le
  have e : S.linkIdeal 𝔰 ≤ 𝔱 ↔ ∀ i j, i < j → S.zeta ∈ S.ratios 𝔰 i j → S.zeta ∈ S.ratios 𝔱 i j ∧ S.zeta' ∈ S.ratios 𝔱 i j := by
    simp only [linkIdeal, iSup_le_iff, Ideal.map_le_iff_le_comap, Ideal.span_le, Set.pair_subset_iff, SetLike.mem_coe]
  rw [sup_le_iff, e]
  refine ⟨fun t => ⟨t.eis_le, fun i j lt z => ?_⟩, fun ⟨a, b⟩ => ⟨‹_›, a, fun j hj => ?_⟩⟩
  · obtain ⟨k, hk, l, -⟩ := t.seed j (Nat.zero_lt_of_lt lt)
    obtain ⟨_, -, -, u⟩ := h.seed j (Nat.zero_lt_of_lt lt)
    obtain rfl : k = i := (u k hk (m _ _ l.zeta_mem)).trans (u i lt z).symm
    exact ⟨l.zeta_mem, l.zeta'_mem⟩
  · obtain ⟨i, lt, l, u⟩ := h.seed j hj
    exact ⟨i, lt, (b i j lt l.zeta_mem).elim (l.of_le (m i j) (by rw [Ideal.mem_comap, map_natCast]; exact a p_mem_eis)), fun k hk z => u k hk (m _ _ z)⟩

theorem Sd.sum_apply {M : Type} [CommGroup M] (χ : Fin N → F.G →* M) (t) : S.sum χ t = ∏ i, S.desc (χ i) (S.art (t i)) := MonoidHom.finset_prod_apply ..
theorem sum_emb {M : Type} [CommGroup M] (χ : Fin N → F.G →* M) (i a) : S.sum χ (S.emb i a) = S.desc (χ i) (S.art a) := by
  rw [Sd.sum_apply, Fintype.prod_eq_single i fun j hj => by rw [Sd.emb_apply, if_neg hj, map_one, map_one], Sd.emb_apply, if_pos rfl]
theorem sum_sub_one_mem {χ : Fin N → F.G →* Rˣ} {J : Ideal R} (h : ∀ i, S.Has (χ i)) (h1 : ∀ i g, (χ i g : R) - 1 ∈ J) (t) : (S.sum χ t : R) - 1 ∈ J := by
  rw [← Ideal.Quotient.eq, Sd.sum_apply, Units.coe_prod, map_prod, map_one]
  exact Finset.prod_eq_one fun i _ => by rw [← S.toCl_out (S.art _), S.desc_toCl (h i)]; exact Ideal.Quotient.eq.2 (h1 i _)

theorem ratios_sum (hU : S.HasSplitArtinAndInjectiveUnits) [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] [PComplete p R] (ι : O →+* R) {χ : Fin N → F.G →* Rˣ}
    (h : ∀ i, S.Has (χ i)) (h1 : ∀ i g, (χ i g : R) - 1 ∈ maximalIdeal R) (𝔭 : Ideal R) :
    S.ratios (𝔭.comap (Pt.ofChr ι (S.sum χ))) = S.characterRatioIdeals χ 𝔭 ∧ ∀ i, S.GlobalCharacterIdeal O i ≤ RingHom.ker (Pt.ofChr ι (S.sum χ)) := by
  have s : Pt.Small p (S.sum χ) := ⟨maximalIdeal R, ‹_›, PComplete.mem_maximalIdeal p R, sum_sub_one_mem h h1⟩
  refine ⟨funext₂ fun i j => ?_, fun i => IU_le_ker_iff.2 fun a ha => by rw [Pt.chr_ofChr ι s, sum_emb, S.mem_U.1 ha, map_one]⟩
  have e : (S.sum χ).comp (S.glob i / S.glob j).toMonoidHom = S.desc (χ i / χ j) := MonoidHom.ext fun c => by
    change S.sum χ ((S.glob i / S.glob j) c) = _
    rw [Sd.glob_div, map_div, sum_emb, sum_emb, hU.artin_section, ← S.toCl_out c, S.desc_toCl (h i), S.desc_toCl (h j),
      S.desc_toCl fun g hg => by simp [h i g hg, h j g hg]]; rfl
  change 𝔭.comap ((Pt.ofChr ι (S.sum χ)).pull (S.glob i / S.glob j)).zp = _
  rw [Pt.ofChr_pull _ ι s, Pt.ofCharacter_padicIntPoint, e]; rfl

variable [IsLocalRing R] [IsLocalRing R'] {x : Pt O (S.Tor N) R}
theorem Near.of_complete [IsAdicComplete (maximalIdeal R) R] (h : S.IsSeedPt x.centre) : S.Near x :=
  ⟨complete_of_le ‹_› (eis_fg.map x) ((Ideal.map_le_iff_le_comap.2 h.eis_le).trans Ideal.le_radical), h⟩
theorem Near.of_nilpotent (h : S.IsSeedPt x.centre) {k : ℕ} (hk : S.eis O N ^ k ≤ RingHom.ker x) : S.Near x :=
  ⟨complete_of_nilpotent ⟨k, by rw [← Ideal.map_pow]; exact (Ideal.map_eq_bot_iff_le_ker _).2 hk⟩, h⟩
theorem Near.pComplete (h : S.Near x) : PComplete p R :=
  have := h.complete; .of_mem ((S.eis O N).map x) (map_natCast x p ▸ Ideal.mem_map_of_mem x p_mem_eis)
theorem Near.of_le (h : S.Near x) {M : ℕ} {y : Pt O (S'.Tor M) R} (le : (S'.eis O M).map y ≤ (S.eis O N).map x) (s : S'.IsSeed (S'.ratios y.centre)) : S'.Near y :=
  ⟨complete_of_le h.complete (eis_fg.map y) (le.trans Ideal.le_radical), Ideal.comap_isPrime _ _,
    Ideal.map_le_iff_le_comap.1 (le.trans (Ideal.map_le_iff_le_comap.2 h.seed.eis_le)), s⟩
theorem Near.trunc {x : Pt O (S.Tor (N + 1)) R} (h : S.Near x) : S.Near (x.pull (S.trunc N)) :=
  h.of_le (Ideal.map_le_iff_le_comap.2 fun _ m => Ideal.mem_map_of_mem x (eis_succ.ge (Ideal.mem_sup_left (Ideal.mem_map_of_mem (push O (S.trunc N)) m))))
    h.seed.trunc.seed
theorem Near.map_finite [IsNoetherianRing R] (h : S.Near x) {g : R →+* R'} (hg : g.Finite) : S.Near (x.map g) := by
  refine ⟨Ideal.map_map x g ▸ complete_of_finite h.complete hg, ?_⟩
  change S.IsSeedPt (((maximalIdeal R').comap g).comap x)
  rw [eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' g hg.to_isIntegral (maximalIdeal R'))]
  exact h.seed
theorem Near.iwasawa [PComplete p R] (h : S.Near x) (Γ : Type) [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] :
    S.Near (x.map (algebraMap R (Iwasawa R Γ))) := by
  have := h.complete
  refine ⟨complete_of_le (isAdicComplete Γ ((S.eis O N).map x) (map_natCast x p ▸ Ideal.mem_map_of_mem x p_mem_eis)) (eis_fg.map _)
    (((Ideal.map_map x _).ge.trans le_sup_left).trans Ideal.le_radical), ?_⟩
  rw [Pt.centre_map]; exact h.seed
theorem Near.bc (hx : S.Near x) (hU : S.HasSplitArtinAndInjectiveUnits) (hU' : S'.HasSplitArtinAndInjectiveUnits) (h : F' ≤ F) (e : S.set = S'.set) :
    (S'.eis O N).map (x.pull (S'.toTor S N h)) ≤ (S.eis O N).map x ∧
    S'.ratios (x.pull (S'.toTor S N h)).centre = (fun i j => (S.ratios x.centre i j).comap (push ℤ_[p] (Cl.map h e.le))) ∧
    (S'.IsSeed (S'.ratios (x.pull (S'.toTor S N h)).centre) → S'.Near (x.pull (S'.toTor S N h))) :=
  have le : (S'.eis O N).map (x.pull (S'.toTor S N h)) ≤ (S.eis O N).map x :=
    Ideal.map_le_iff_le_comap.2 (eis_le_comap (art_mapH_eq_map_art S' S h e) (Ideal.le_comap_map (f := x)))
  ⟨le, ratios_comap hU hU' (art_mapH_eq_map_art S' S h e) hx.seed.eis_le, hx.of_le le⟩
omit [IsLocalRing R] in
theorem Unr.sub_one_mem {x : Pt O (T.Tor N) R} (hu : T.Unr S x) (h : S ≤ T) {J : Ideal R} (hJ : T.eis O N ≤ J.comap x) (i) {a : T.H}
    (ha : Lev.lower h (T.art a) = 1) : of O (T.emb i a) - 1 ∈ J.comap x := by
  let K : Subgroup T.H := (Sd.ch (J.comap x)).ker.comap (T.emb i).toMonoidHom
  have : (Cl.map (le_refl F.G) (S := S.set) (T := T.set) h).toMonoidHom.ker ≤ K.map T.art.toMonoidHom := by
    refine (Cl.ker_map F.K _).le.trans (Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_)
      (((Sd.isClosed_ker _).preimage (T.emb i).continuous).isCompact.image T.art.continuous).isClosed)
    rintro _ ⟨w, hw, g, hg, rfl⟩
    refine ⟨T.loc w g, (Sd.character_eq_one_iff_sub_one_mem (a := T.emb i _)).2 ?_, (T.artin_loc hw.1 ⟨g, hg.2⟩ (w.I_le_D hg.1)).trans (cl_of_mem _).symm⟩
    rw [Ideal.mem_comap, map_sub, ← Pt.coe_chr, hu w hw.2 g hg.1, map_one, Units.val_one, sub_self]; exact J.zero_mem
  obtain ⟨b, hb, e⟩ := this ha
  have : a / b ∈ K := Sd.character_eq_one_iff_sub_one_mem.2 ((eis_le_iff.1 hJ).2 i _ (by rw [mem_U, map_div]; exact div_eq_one.2 e.symm))
  exact Sd.character_eq_one_iff_sub_one_mem.1 (show a ∈ K from div_mul_cancel a b ▸ K.mul_mem this hb)
theorem Near.lower {x : Pt O (T.Tor N) R} (hx : T.Near x) (hU : S.HasSplitArtinAndInjectiveUnits) (hU' : T.HasSplitArtinAndInjectiveUnits) (h : S ≤ T) (hu : T.Unr S x) :
    (S.eis O N).map (x.pull (S.toTor T N le_rfl)) ≤ (T.eis O N).map x ∧
    T.ratios x.centre = (fun i j => (S.ratios (x.pull (S.toTor T N le_rfl)).centre i j).comap (push ℤ_[p] (Lev.lower h))) ∧
    (S.IsSeed (S.ratios (x.pull (S.toTor T N le_rfl)).centre) → S.Near (x.pull (S.toTor T N le_rfl))) := by
  have m (a) : Lev.lower h (T.art (S.mapH T le_rfl a)) = S.art a := S.map_art_mapH_eq_art h a
  have le : (S.eis O N).map (x.pull (S.toTor T N le_rfl)) ≤ (T.eis O N).map x := by
    refine Ideal.map_le_iff_le_comap.2 (eis_le_iff.2 ⟨?_, fun i a ha => ?_⟩) <;> rw [Ideal.mem_comap, Pt.pull_apply]
    · rw [map_natCast]; exact Ideal.mem_map_of_mem x p_mem_eis
    · rw [map_sub, map_one, push_of, torMap_emb]; exact hu.sub_one_mem h Ideal.le_comap_map i ((m a).trans ha)
  refine ⟨le, ?_, hx.of_le le⟩
  have k (i a) : Sd.ch x.centre (T.emb i (T.sec a)) = Sd.ch x.centre (T.emb i (S.mapH T le_rfl (S.sec (Lev.lower h a)))) := by
    rw [← div_eq_one, ← map_div, ← map_div, Sd.character_eq_one_iff_sub_one_mem]
    exact hu.sub_one_mem h hx.seed.eis_le i (by rw [map_div, map_div, m, hU.artin_section, hU'.artin_section, div_self'])
  rw [Pt.centre_pull]
  generalize x.centre = I at k
  ext i j μ
  rw [Sd.mem_ratios, Ideal.mem_comap, Sd.mem_ratios, Ideal.mem_comap, ← push_mapCoeff, push_push, push_push]
  exact Sd.push_mem_congr (fun a => by simp only [ContinuousMonoidHom.comp_toFun, Sd.glob_div, map_div, torMap_emb, k]) _

end ArtinAllFields.Fld.Lev
