import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.Defs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.LociLemmas.FrameChanges
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Twists.Frame
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂
open CategoryTheory IsLocalRing Gal Ex Function
open Pat (OO ultraLimitHom StageIndex₂)
open ArtinSoluble.CA (IsCNL)
variable {p : ℕ} [Fact p.Prime] {W A B B' H K : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {n b : ℕ} {S : D.K.Lev}
  [CommRing A] [CommRing B] [CommRing B'] [CommRing H] [Field K]

namespace PermAux
variable {O : Type} [CommRing O] [IsScal p O] (σ : CharacterOrdering D n) {k : ℕ}

theorem rel₀_le (f : 𝕋 O D.K n →ₐ[O] 𝕋 O D.K n) (δ : ∀ v g i, f ((uT O D.K n).δ v g i) = (uT O D.K n).δ v g (σ v i))
    (η : ∀ v i, f ((uT O D.K n).η v i) = (uT O D.K n).η v i) {r} (m : r ∈ rel₀ O n S) : f r ∈ rel₀ O n S := HeckeTwists.mem_rel₀ fun B _ _ _ g _ l => by
  have := Rep.local_comp g f
  obtain ⟨c, z⟩ := (rel₀_le_ker g).1 l
  refine (rel₀_le_ker (g.comp f)).2 ?_ m
  simp only [AlgHom.comp_apply, δ, η]
  exact ⟨fun v i => c v _, z⟩

theorem comap_eq {I : Ideal (𝕋 O D.K n)} (h : ∀ σ : CharacterOrdering D n, I ≤ I.comap (permuteCharacters O σ)) : I.comap (permuteCharacters O σ) = I :=
  (h σ).antisymm' fun r m => LociLemmas.perm_inv (inv_mul_cancel σ) r ▸ Ideal.mem_comap.1 (h σ⁻¹ m)

theorem map_tr (f : A →+* B) (P : Dat D.K n A) (μ : Mark D.K) : f (μ.tr P) = μ.tr (P.map f) := by
  cases μ with
  | wild v g => exact map_sum ..
  | tame v a b =>
    have m : (P.Q v).Monic := Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ (HeckeTwists.Q_deg P v) (by simp [HeckeTwists.Q_gt P v n.lt_succ_self])
    simp only [Mark.tr, map_sum, ← Polynomial.coeff_map, Polynomial.map_modByMonic f m, HeckeTwists.Q_map]
    simp [HeckeTwists.poly_map, Dat.map]

theorem map_frobSum {G : Type} [Mul G] (f : A →+* B) (T : G → A) (m g) : f (frobSum T m g) = frobSum (f ∘ T) m g := by
  induction m with
  | zero => exact f.map_one
  | succ m ih => simp [frobSum, ih]

theorem rotate {Q : Equiv.Perm (Fin (k + k + 1 + 1)) → ℕ → Prop} (nil : Q 1 0)
    (step : ∀ π c (j : Fin (k + k + 1)), Q π c → k < (π j.succ).1 → Q (π * Equiv.swap j.castSucc j.succ) (c + 1)) :
    ∃ π, Q π ((k + 1) ^ 2) ∧ ∀ i, (π i).1 = if i.1 ≤ k then k + 1 + i.1 else i.1 - (k + 1) := by
  let R (a t : ℕ) := ∃ π, Q π (a * (k + 1) + t) ∧ ∀ i : Fin (k + k + 1 + 1), (i.1 < a → (π i).1 = k + 1 + i) ∧ (a ≤ i.1 → i + t ≤ a + k → (π i).1 + a = i) ∧
    (i + t = a + k + 1 → (π i).1 = k + 1 + a) ∧ (a + k + 1 < i + t → i ≤ a + k + 1 → (π i).1 + a + 1 = i) ∧ (a + k + 1 < i → (π i).1 = i)
  have row (a) (l : a ≤ k) (h : R a 0) (t) (lt : t ≤ k + 1) : R a t := by
    induction t with
    | zero => exact h
    | succ t ih =>
      obtain ⟨π, q, e⟩ := ih (by omega)
      obtain ⟨j, hj⟩ : ∃ j : Fin (k + k + 1), j.1 + t = a + k := ⟨⟨a + k - t, by omega⟩, by simp only; omega⟩
      have x := (e j.castSucc).2.1 (by simp; omega) hj.le
      have y := (e j.succ).2.2.1 (by simp; omega)
      refine ⟨_, step π _ j q (by omega), fun i => ?_⟩
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
      simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at x ⊢
      split_ifs
      · omega
      · omega
      obtain ⟨e₁, e₂, -, e₄, e₅⟩ := e i
      exact ⟨e₁, fun u _ => e₂ u (by omega), by omega, fun _ => e₄ (by omega), e₅⟩
  have all (a) (l : a ≤ k + 1) : R a 0 := by
    induction a with
    | zero => exact ⟨1, by simpa using nil, fun i => by rw [Equiv.Perm.one_apply]; omega⟩
    | succ a ih =>
      obtain ⟨π, q, e⟩ := row a (by omega) (ih (by omega)) _ le_rfl
      exact ⟨π, by simpa [add_mul] using q, fun i => by have := e i; omega⟩
  obtain ⟨π, q, e⟩ := all _ le_rfl
  exact ⟨π, by simpa [sq] using q, fun i => by have := e i; split_ifs <;> omega⟩

theorem last_val {v} (h : v ∈ DistinguishedWildPrimes D) (i) : (CharacterOrdering.last D (k + k + 1) v i).1 = if i.1 ≤ k then k + 1 + i.1 else i.1 - (k + 1) := by
  rw [CharacterOrdering.last, if_pos h, Equiv.coe_addLeft, Fin.val_add, Fin.val_ofNat, Nat.mod_add_mod, show (k + k + 1) / 2 = k by omega]
  split_ifs
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt] <;> omega

theorem map_relWt : (relWt O n (σ.blk b)).map (permuteCharacters O σ) = relWt O n (blk D b) := by
  have e (v) (i : Fin (n + 1)) : (σ.blk b).wt v i = (blk D b).wt v (σ v i) := dif_pos i.2
  have c (g : D.K.G) (h) : permuteCharacters O σ (epow O g h) = epow O g h := AlgHom.commutes ..
  refine (Ideal.map_span ..).trans (congrArg _ (subset_antisymm ?_ ?_))
  · rintro _ ⟨_, ⟨v, g, i, h, w, m, rfl⟩, rfl⟩
    exact ⟨v, g, σ v i, h, e v i ▸ w, m, by rw [map_sub, LociLemmas.permuteCharacters_delta, c]⟩
  · rintro _ ⟨v, g, i, h, w, m, rfl⟩
    obtain ⟨i, rfl⟩ := (σ v).surjective i
    exact ⟨_, ⟨v, g, i, h, (e v i).trans w, m, rfl⟩, by rw [map_sub, LociLemmas.permuteCharacters_delta, c]⟩
end PermAux

namespace Ex
variable {O : Type} [CommRing O] [IsScal p O] (σ : CharacterOrdering D n) {k : ℕ}
theorem uT_map_permuteCharacters : (uT O D.K n).map (permuteCharacters O σ) = { uT O D.K n with δ := fun v g i => (uT O D.K n).δ v g (σ v i) } :=
  Dat.map_hom fun a => by rw [LociLemmas.perm_co σ (uT O D.K n), HeckeTwists.uT_co_eq_X]; exact Ser.X_mem _
theorem permuteCharacters_one : permuteCharacters O (1 : CharacterOrdering D n) = .id _ _ := LociLemmas.perm_one
theorem permuteCharacters_last : permuteCharacters O (.last D n) = swapParameters O D n := by
  classical
  have e (v i) : CharacterOrdering.last D n v i = if v ∈ DistinguishedWildPrimes D then sh (n / 2 + 1) i else i := by
    by_cases h : v ∈ DistinguishedWildPrimes D <;> simp [CharacterOrdering.last, h, sh, Fin.ext_iff, Fin.val_add]
  simp only [permuteCharacters, swapParameters, Par.swap, e]
theorem permuteCharacters_rev (v i) : permuteCharacters O σ ((uT O D.K n).rev v i) = (uT O D.K n).rev v i :=
  Fr.map_rev (permuteCharacters O σ).toRingHom (fun i => LociLemmas.permuteCharacters_X σ (.a v i)) i
theorem comap_permuteCharacters_rel0 : (rel₀ O n S).comap (permuteCharacters O σ) = rel₀ O n S :=
  PermAux.comap_eq σ fun σ _ => PermAux.rel₀_le σ _ (LociLemmas.permuteCharacters_delta σ) fun v i => LociLemmas.permuteCharacters_X σ (.η v i)
theorem permuteCharacters_trace (μ : Mark D.K) : permuteCharacters O σ (μ.tr (uT O D.K n)) = μ.tr (uT O D.K n) := by
  refine (PermAux.map_tr (permuteCharacters O σ).toRingHom _ μ).trans ((congrArg (Mark.tr · μ) (uT_map_permuteCharacters σ)).trans ?_)
  cases μ with
  | wild v g => exact Equiv.sum_comp (σ v) ((uT O D.K n).δ v g)
  | tame v a b => simp only [Mark.tr, Dat.Q]
theorem comap_permuteCharacters_rels : (rels O D n S).comap (permuteCharacters O σ) = rels O D n S := PermAux.comap_eq σ fun σ => by
  refine (sup_le_sup ((sup_le_sup (comap_permuteCharacters_rel0 σ).ge ?_).trans (Ideal.le_comap_sup _)) ?_).trans (Ideal.le_comap_sup _)
  all_goals refine Ideal.span_le.2 fun r m => Ideal.mem_comap.2 (Ideal.subset_span ((?_ : permuteCharacters O σ r = r).symm ▸ m))
  · obtain ⟨μ, ν, -, -, -, rfl⟩ := m
    rw [map_sub, permuteCharacters_trace, permuteCharacters_trace]
  · obtain ⟨g, rfl⟩ := m
    refine (PermAux.map_frobSum (permuteCharacters O σ).toRingHom _ _ g).trans (congrArg (frobSum · _ g) (funext fun g => ?_))
    rw [comp_apply, Dat.T]
    split_ifs
    exacts [permuteCharacters_trace σ _, map_zero _]
theorem blk_one (hb : b + 2 * D.b ≤ n) : (1 : CharacterOrdering D n).blk b = blk D b := by
  refine congrArg (fun f => ({ wt := f } : Cond D.K)) (funext₂ fun v i => ?_)
  by_cases h : i < n + 1
  · exact dif_pos h
  · exact (dif_neg h).trans (if_neg fun l => by have : i < b + (2 * D.b + 1) := l.2.2; omega).symm
theorem blk_last (hb : b + 2 * D.b ≤ k) : (CharacterOrdering.last D (k + k + 1)).blk b = blk D (k + 1 + b) := by
  refine congrArg (fun f => ({ wt := f } : Cond D.K)) (funext₂ fun v i => ?_)
  by_cases m : v ∈ DistinguishedWildPrimes D; swap
  · simp [blk, m]
  simp only [PermAux.last_val m, blk, m, true_and, Const.N]
  generalize ((if up v.1 = true then 1 else -1) * D.κ : ℤ) = c
  split_ifs <;> first | rfl | (exfalso; omega) | exact congrArg (fun x => some (c * x)) (by omega)
theorem path_last (hb : b + 2 * D.b ≤ k) : (CharacterOrdering.last D (k + k + 1)).Path b (degree D k) := by
  classical
  have key (s : Finset (WildPrime D.K)) (h : ∀ v ∈ s, v ∈ DistinguishedWildPrimes D) :
      CharacterOrdering.Path b (s.piecewise (CharacterOrdering.last D (k + k + 1)) 1) ((k + 1) ^ 2 * ∑ v ∈ s, v.1.place.locDeg D.K.G) := by
    induction s using Finset.induction with
    | empty => rw [Finset.piecewise_empty]; exact .nil
    | insert v s nv ih =>
      rw [Finset.forall_mem_insert] at h
      rw [Finset.piecewise_insert, Finset.sum_insert nv, mul_add, add_comm (_ * _)]
      replace ih := ih h.2
      have one : s.piecewise (CharacterOrdering.last D (k + k + 1)) 1 v = 1 := Finset.piecewise_eq_of_notMem _ _ _ nv
      generalize s.piecewise (CharacterOrdering.last D (k + k + 1)) 1 = σ, (k + 1) ^ 2 * ∑ v ∈ s, v.1.place.locDeg D.K.G = c at *
      obtain ⟨π, q, e⟩ := PermAux.rotate (k := k) (Q := fun π m => CharacterOrdering.Path b (update σ v π) (c + m * v.1.place.locDeg D.K.G))
        (by simpa [← one] using ih) fun π m j q l => by
          have := q.step (v := v) (j := j) ⟨h.1, .inr ((dif_pos j.succ.2).trans (if_neg fun u => by
            have : (update σ v π v j.succ).1 < b + (2 * D.b + 1) := u.2.2
            rw [update_self] at this; omega))⟩
          convert this using 1
          · funext u; by_cases e : u = v <;> simp [CharacterOrdering.step, e]
          · ring
      rwa [show CharacterOrdering.last D (k + k + 1) v = π from Equiv.ext fun i => Fin.ext ((PermAux.last_val h.1 i).trans (e i).symm)]
  have f := (DistinguishedWildPrimes D).toFinite
  rw [degree, finsum_mem_eq_finite_toFinset_sum _ f]
  convert key f.toFinset (by simp) using 1
  funext v; by_cases m : v ∈ DistinguishedWildPrimes D <;> simp [CharacterOrdering.last, m]
end Ex

namespace PermAux
variable (𝔣 : Frame W n S)

theorem inj {a a'} (h : 𝔣.ι a - 𝔣.ι a' ∈ rel₀ (OO W) n S) : a = a' := sub_eq_zero.1 (𝔣.inj.le (Ideal.mem_comap.2 (map_sub 𝔣.ι a a' ▸ h)))

theorem exists_kap {c : TCo D.K n} (h : ∀ v i, c = .a v i → v.1 ∈ S.primes) : ∃ a, HeckeTwists.kap 𝔣 a - Ser.X _ c ∈ rel₀ (OO W) n S := by
  obtain ⟨B, _, π, e⟩ : ∃ (B : Type) (_ : CommRing B) (π : 𝕋 (OO W) D.K n →+* B), ∀ {a b}, π a = π b ↔ a - b ∈ rel₀ (OO W) n S := ⟨_, _, _, Ideal.Quotient.eq⟩
  simp only [← e]
  have one (P : Dat D.K n B) (s) : HeckeTwists.twist s 1 P = P := by ext <;> simp [HeckeTwists.twist, HeckeTwists.mv, HeckeTwists.poly_lt, HeckeTwists.Q_lt]
  rw [← HeckeTwists.uT_co_eq_X, ← Rep.dat_co_map, ← one (Dat.map _ _) ((π.comp (HeckeTwists.kap 𝔣)).comp (algebraMap _ _))]
  refine HeckeTwists.twist_mem (π.comp (HeckeTwists.kap 𝔣)) _ _ ⟨.X 𝔣.w, congrArg π ((HeckeTwists.kap_X 𝔣 _).trans (congrArg _ 𝔣.var_w))⟩ (fun v g i => ⟨_, e.2 (HeckeTwists.kap_δ 𝔣 v g i)⟩) (fun v i => ?_)
    fun v i q j => ⟨(-1) ^ (j.1 + 1) * 𝔣.y.s ⟨⟨v, h v i q⟩, v.2⟩ j, ?_⟩
  · by_cases m : v.1 ∈ S.primes
    · exact ⟨_, congrArg π (HeckeTwists.kap_η 𝔣 ⟨⟨v, m⟩, v.2⟩ i)⟩
    refine ⟨0, (e.2 ?_).symm⟩
    rw [map_zero, sub_zero]
    exact HeckeTwists.mem_rel₀ fun B _ _ _ g _ l => ((rel₀_le_ker g).1 l).2 v m i
  · simp [HeckeTwists.kap_s, HeckeTwists.rev_map, ← mul_assoc, ← mul_pow]

theorem nonunit {a c} (h : 𝔣.ι a - Ser.X _ c ∈ rel₀ (OO W) n S) : ¬ IsUnit a := fun u => by
  have := Fr.completeNoetherianLocal_powerSeries W (Fin 𝔣.r)
  have := Fr.isCNL_ultrapower 𝔣.Λ
  exact (Submodule.sub_mem_iff_left _ (Ser.X_mem c)).1 (le_maximalIdeal (fun t => one_ne_zero (α := OO 𝔣.Λ) (𝔣.inj.le (t.ge trivial : 𝔣.ι 1 ∈ _))) h) (u.map _)

variable (S) in
def IsLevelVariable (c : TCo D.K n) : Prop := ∀ v i, c = .a v i → v.1 ∈ S.primes

theorem exists_proj : ∃ (κ : 𝕋 (OO W) D.K n →+* OO 𝔣.Λ) (z : 𝕋 (OO W) D.K n →ₐ[OO W] 𝕋 (OO W) D.K n), (∀ r, 𝔣.ι (κ r) - z r ∈ rel₀ (OO W) n S) ∧
    (∀ (σ : CharacterOrdering D n) a, z (permuteCharacters _ σ (𝔣.ι a)) = permuteCharacters _ σ (𝔣.ι a)) ∧ ∀ c, IsLevelVariable S c → z (Ser.X _ c) = Ser.X _ c := by
  classical
  obtain ⟨e, he⟩ := Fr.frame_equiv 𝔣
  have hj := Ser.ev_X (O := OO W) fun k => Ser.X_mem (O := OO W) (𝔣.var k)
  generalize Ser.ev (OO W) (fun k => Ser.X (OO W) (𝔣.var k)) = j at he hj
  obtain ⟨z, hz⟩ := AnalyticLocalRing.ex (O := OO W) (fun c : TCo D.K n => if IsLevelVariable S c then Ser.X (OO W) c else 0) fun c => by split_ifs; exacts [Ser.X_mem _, zero_mem _]
  have ex (c : TCo D.K n) : ∃ a, a ∈ maximalIdeal _ ∧ j a - z (Ser.X _ c) ∈ rel₀ (OO W) n S := by
    rw [hz]
    split_ifs with h
    · obtain ⟨a, m⟩ := exists_kap 𝔣 h
      exact ⟨e (ultraLimitHom _ fun _ => a), fun u => nonunit 𝔣 m (u.of_map e _), he _ ▸ m⟩
    · exact ⟨0, zero_mem _, by rw [map_zero, sub_zero]; exact zero_mem _⟩
  choose a m ha using ex
  obtain ⟨κ, hκ⟩ := AnalyticLocalRing.ex (O := OO W) a m
  refine ⟨e.symm.toRingHom.comp κ.toRingHom, z, fun r => ?_, fun σ a => ?_, fun c h => (hz c).trans (if_pos h)⟩
  · rw [he, show e (e.symm.toRingHom.comp κ.toRingHom r) = κ r from e.apply_symm_apply _]
    exact Ser.sub_mem (j.comp κ) z (fun c => by rw [AlgHom.comp_apply, hκ]; exact ha c) r
  rw [he]
  refine AlgHom.congr_fun (Ser.hom_ext (z.comp ((permuteCharacters _ σ).comp j)) ((permuteCharacters _ σ).comp j) fun k => ?_) _
  simp only [AlgHom.comp_apply, hj, LociLemmas.permuteCharacters_X, hz]
  refine if_pos fun v i q => 𝔣.mem k v i ?_
  generalize 𝔣.var k = c at q
  rcases c with (_ | _) | _ | _ <;> first | exact q | cases q
end PermAux

namespace Frame
variable (𝔣 : Frame W n S) (σ τ : CharacterOrdering D n)
theorem iota_wR : 𝔣.ι 𝔣.wInLimitRing = (uT _ _ n).w := (𝔣.ι_X _).trans (congrArg _ 𝔣.var_w)
theorem exists_var {c : TCo D.K n} (h : ∀ v i, c = .a v i → v.1 ∈ S.primes) : ∃ a, 𝔣.ι a - Ser.X _ c ∈ rel₀ _ n S :=
  (PermAux.exists_kap 𝔣 h).elim fun _ m => ⟨_, m⟩
theorem exists_retr : ∃ κ : 𝕋 (OO W) D.K n →+* OO 𝔣.Λ, κ.comp 𝔣.ι = .id _ ∧ rel₀ _ n S ≤ RingHom.ker κ ∧ ∀ 𝔠, (relWt _ n 𝔠).map κ = 𝔣.weightIdeal₂ 𝔠 := by
  obtain ⟨κ, z, e, fix, X⟩ := PermAux.exists_proj 𝔣
  have δ (v g i) : z ((uT (OO W) D.K n).δ v g i) = (uT (OO W) D.K n).δ v g i := (map_add z ..).trans (congrArg₂ _ (map_one z) (X _ nofun))
  have ret (a) : κ (𝔣.ι a) = a := PermAux.inj 𝔣 <| by
    have f := fix 1 a
    rw [permuteCharacters_one, AlgHom.id_apply] at f
    simpa only [f] using e (𝔣.ι a)
  have ker : rel₀ _ n S ≤ RingHom.ker κ := fun r m =>
    𝔣.inj.le ((Submodule.sub_mem_iff_left _ (PermAux.rel₀_le 1 z δ (fun v i => X (.η v i) nofun) m)).1 (e r))
  refine ⟨κ, RingHom.ext ret, ker, fun 𝔠 => le_antisymm (Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 fun r m => ?_)) fun a m => ?_⟩
  · refine Submodule.mem_sup.2 ⟨_, e r, r, Ideal.subset_span m, ?_⟩
    obtain ⟨v, g, i, h, -, -, rfl⟩ := m
    rw [map_sub z, δ, epow, z.commutes, sub_add_cancel]
  · rw [← ret a]
    exact (sup_le (ker.trans (Ideal.ker_le_comap κ)) Ideal.le_comap_map : _ ≤ ((relWt _ n 𝔠).map κ).comap κ) m

theorem iota_framePermuteCharacters (a) : 𝔣.ι (𝔣.framePermuteCharacters σ a) - permuteCharacters _ σ (𝔣.ι a) ∈ rel₀ _ n S := by
  obtain ⟨κ, z, e, fix, -⟩ := PermAux.exists_proj 𝔣
  refine Classical.epsilon_spec (p := fun f : OO 𝔣.Λ →+* OO 𝔣.Λ => ∀ a, 𝔣.ι (f a) - permuteCharacters _ σ (𝔣.ι a) ∈ rel₀ _ n S)
    ⟨κ.comp ((permuteCharacters _ σ).toRingHom.comp 𝔣.ι), fun a => ?_⟩ a
  have := e (permuteCharacters _ σ (𝔣.ι a))
  rwa [fix] at this
theorem framePermuteCharacters_eq_of_rep {a a' r} (h : 𝔣.ι a - r ∈ rel₀ _ n S) (h' : 𝔣.ι a' - permuteCharacters _ σ r ∈ rel₀ _ n S) : 𝔣.framePermuteCharacters σ a = a' := PermAux.inj 𝔣 <| by
  have := sub_mem (add_mem (𝔣.iota_framePermuteCharacters σ a) (Ideal.mem_comap.1 ((comap_permuteCharacters_rel0 σ).ge h))) h'
  rwa [map_sub, sub_add_sub_cancel, sub_sub_sub_cancel_right] at this
theorem framePermuteCharacters_eq {a a'} (h : 𝔣.ι a' - permuteCharacters _ σ (𝔣.ι a) ∈ rel₀ _ n S) : 𝔣.framePermuteCharacters σ a = a' := 𝔣.framePermuteCharacters_eq_of_rep σ (by rw [sub_self]; exact zero_mem _) h
theorem exists_permΛ : ∃ φ : 𝔣.Λ →ₐ[W] 𝔣.Λ, IsLocalHom φ ∧ ∀ a : StageIndex₂ → 𝔣.Λ, 𝔣.framePermuteCharacters σ (ultraLimitHom _ a) = ultraLimitHom _ (φ ∘ a) := by
  have := Fr.completeNoetherianLocal_powerSeries W (Fin 𝔣.r)
  have := Fr.isCNL_ultrapower 𝔣.Λ
  choose c e using fun k => PermAux.exists_kap 𝔣 (c := LociLemmas.permCo σ (𝔣.var k)) fun v i q => 𝔣.mem k v i <| by
    generalize 𝔣.var k = c at q
    rcases c with (_ | _) | _ | _ <;> first | exact q | cases q
  obtain ⟨φ, l, x⟩ := HeckeTwists.exists_subst c fun k u => PermAux.nonunit 𝔣 (e k) (u.map _)
  have X (k) : 𝔣.framePermuteCharacters σ (ultraLimitHom _ fun _ => .X k) = ultraLimitHom _ fun _ => c k := 𝔣.framePermuteCharacters_eq σ (by rw [𝔣.ι_X, LociLemmas.permuteCharacters_X]; exact e k)
  refine ⟨φ, l, HeckeTwists.seq_ext ((𝔣.framePermuteCharacters σ).comp (ultraLimitHom _)) ((ultraLimitHom _).comp (φ.toRingHom.compLeft StageIndex₂)) (fun c => (𝔣.framePermuteCharacters_eq σ ?_).symm)
    (fun k => ?_) fun k => (X k).trans (by rw [← x]; rfl)⟩
  · change 𝔣.ι (ultraLimitHom _ (φ ∘ MvPowerSeries.C ∘ c)) - _ ∈ _
    rw [show φ ∘ MvPowerSeries.C ∘ c = MvPowerSeries.C ∘ c from funext fun i => φ.commutes (c i), 𝔣.scalar, AlgHom.commutes, sub_self]
    exact zero_mem _
  · rw [RingHom.comp_apply, X]; exact PermAux.nonunit 𝔣 (e k)
theorem framePermuteCharacters_one : 𝔣.framePermuteCharacters 1 = .id _ := RingHom.ext fun a => 𝔣.framePermuteCharacters_eq 1 (by rw [permuteCharacters_one, RingHom.id_apply, AlgHom.id_apply, sub_self]; exact zero_mem _)
theorem framePermuteCharacters_mul : 𝔣.framePermuteCharacters (σ * τ) = (𝔣.framePermuteCharacters σ).comp (𝔣.framePermuteCharacters τ) := RingHom.ext fun a =>
  (𝔣.framePermuteCharacters_eq_of_rep σ (𝔣.iota_framePermuteCharacters τ a) (by rw [← AlgHom.comp_apply, ← LociLemmas.perm_mul]; exact 𝔣.iota_framePermuteCharacters _ a)).symm
theorem framePermuteCharacters_wR : 𝔣.framePermuteCharacters σ 𝔣.wInLimitRing = 𝔣.wInLimitRing := 𝔣.framePermuteCharacters_eq σ <| by
  rw [iota_wR, show permuteCharacters (OO W) σ (uT _ _ n).w = (uT _ _ n).w from LociLemmas.permuteCharacters_X σ (.par .w), sub_self]; exact zero_mem _
theorem framePermuteCharacters_delta (v g i) : 𝔣.framePermuteCharacters σ (𝔣.δR v g i) = 𝔣.δR v g (σ v i) := 𝔣.framePermuteCharacters_eq_of_rep σ (𝔣.δ v g i) (by rw [LociLemmas.permuteCharacters_delta]; exact 𝔣.δ v g _)
theorem map_wtsR_permR : (𝔣.weightIdeal₂ (σ.blk b)).map (𝔣.framePermuteCharacters σ) = 𝔣.weightIdeal₂ (blk D b) := by
  have s : Surjective (𝔣.framePermuteCharacters σ) := fun a => ⟨𝔣.framePermuteCharacters σ⁻¹ a, by rw [← RingHom.comp_apply, ← framePermuteCharacters_mul, mul_inv_cancel, framePermuteCharacters_one]; rfl⟩
  have t : Bijective (permuteCharacters (OO W) σ) := bijective_iff_has_inverse.2 ⟨permuteCharacters _ σ⁻¹, LociLemmas.perm_inv (inv_mul_cancel σ), LociLemmas.perm_inv (mul_inv_cancel σ)⟩
  have r : (rel₀ (OO W) n S).map (permuteCharacters _ σ) = rel₀ _ n S := (congrArg _ (comap_permuteCharacters_rel0 σ).symm).trans (Ideal.map_comap_of_surjective _ t.2 _)
  refine (congrArg _ (Ideal.ext fun a => ?_)).trans (Ideal.map_comap_of_surjective _ s _)
  rw [weightIdeal₂, ← Ideal.comap_map_of_bijective _ t (I := _ ⊔ _), Ideal.map_sup, r, PermAux.map_relWt]
  have m := Ideal.mem_sup_left (T := relWt (OO W) n (blk D b)) (𝔣.iota_framePermuteCharacters σ a)
  simp only [weightIdeal₂, Ideal.mem_comap]
  exact ⟨fun h => (Submodule.sub_mem_iff_left _ h).1 m, fun h => (Submodule.sub_mem_iff_right _ h).1 m⟩

end ArtinAllFields.EF.RankInduction₂.Frame
