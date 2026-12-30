import Gln.ArtinConjecture.AllFields.BaseChange.FormalExpansion.Good
import Gln.ArtinConjecture.AllFields.BaseChange.Main.Statement
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.KatzExpansion.Expansion
noncomputable section
namespace ArtinAllFields.BaseChange₃
open ArtinSoluble Iwasawa Fld IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T : F.Lev} {n : ℕ} {O A : Type} [CommRing O] [IsCoef p O]
  [CommRing A] [CA.IsCNL A] [PComplete p A] {Th : Theory E O} {𝔰 : Ideal (S.𝔸 O (n + 1))} {θ : S.BoundedMeasures 𝔰} {ρ : Pt O (S.Tor (n + 1)) A}

theorem isFrame_others (hS : S.Large) (hρ : S.Near ρ) (hr : S.IsRegularPt ρ.centre) {ψ} (hψ : ψ ∈ S.homs ℤ_[p])
    (hm : ∃ g, F.ε g = 1 ∧ bar ψ g ≠ 0) (i) : IsFrame S (quots S ρ.centre) ψ (others ρ i) := by
  refine ⟨hS, finite_quots _, fun 𝔭 h => (quots_free hS.toFull hρ.seed hr h).1, hψ, hm, fun T V h hT hV => ?_⟩
  obtain ⟨e, he, hsp⟩ := exists_euler h
  simp only [others, map_prod]
  refine Associated.prod _ _ _ fun k hk => ?_
  have eg : globAt S V k / globAt S V i = (globAt S T k / globAt S T i).comp (Lev.lower h) := by
    refine ContinuousMonoidHom.ext fun c => ?_
    simp only [globAt, dif_pos hT.1.le, dif_pos hV.1.le]
    change S.glob k (Lev.lower _ c) / S.glob i (Lev.lower _ c) = S.glob k (Lev.lower _ (Lev.lower h c)) / S.glob i (Lev.lower _ (Lev.lower h c))
    rw [KatzExpansion.lower_lower]
  have eT : globAt S T k / globAt S T i = (S.glob k / S.glob i).comp (Lev.lower hT.1.le) := by
    refine ContinuousMonoidHom.ext fun c => ?_
    simp [globAt, hT.1.le]; rfl
  rw [eg, ← Pt.pull_pull, Pt.zp_pull_comm, KatzExpansion.taylor_push, show push ℤ_[p] (Lev.lower h) V.zeta = e * T.zeta from he, map_mul]
  refine associated_unit_mul_left _ _ ((KatzExpansion.isUnit_taylor _).2 (not_not.1 fun m => ?_))
  have := KatzExpansion.pt_prime (ρ.pull (globAt S T k / globAt S T i)).zp
  refine (hsp _ this).2 ?_ m
  rw [eT, ← Pt.pull_pull, Pt.zp_pull_comm, Pt.centre_pull, KatzExpansion.centre_pull_eq_comap]
  intro w hw hwT c
  exact hV.2 _ (ratios_mem_quots (Finset.ne_of_mem_erase hk)) w hw (fun m => hwT (hT.1.le m)) ((collides_down hT.1.le).1 c)

theorem reduces_of_isKatz (hθ : Th.IsKatz θ) (h : S.DeepLE T) : Reduces θ 1 h.le := by
  obtain ⟨c, hc⟩ := hθ.reduce T h
  intro R _ y ho hk
  have e := hc y ho
  rw [(Ideal.map_eq_bot_iff_le_ker _).2 ((iSup_le fun i => Lev.IU_le_eis_ideal i).trans hk), Ideal.mem_bot, sub_eq_zero] at e
  rw [e, pow_one]
  exact associated_unit_mul_left _ _ (c.isUnit.map y)

theorem Reduces.expand {m : ℕ} {h : S ≤ T} (hθ : Reduces θ m h) (hρ : S.Near ρ) (le : ρ.centre ≤ 𝔰) (i) :
    ∃ u : (Iwasawa A T.LevelClassGroup)ˣ, expand θ ρ i T - u * (coef T A T.zeta * others ρ i T) ^ m ∈ fib T A := by
  classical
  let q := Ideal.Quotient.mk (fib T A)
  have := hρ.seed.prime
  have e1 : (atChar ρ i T).fst = ρ.map (algebraMap A _) := by
    rw [← Pt.germ_fst, atChar]
    simp only [Pt.fst, Pt.pull_pull]
    congr 1
    ext t <;> simp
  have e2 : ((atChar ρ i T).map q).fst = ρ.map (q.comp (algebraMap A _)) := by
    rw [Pt.fst, Pt.map_pull, ← Pt.fst, e1, Pt.map_map]
  have k : S.eis O (n + 1) ≤ RingHom.ker ((atChar ρ i T).map q).fst := fun a ha => by
    rw [RingHom.mem_ker, e2]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (hρ.seed.eis_le ha)))
  have o : S.Over 𝔰 (atChar ρ i T).fst := e1 ▸ KatzExpansion.over_map hρ le _
  have o' : S.Over 𝔰 ((atChar ρ i T).map q).fst := ⟨by
    rw [(Ideal.map_eq_bot_iff_le_ker _).2 k]; exact complete_of_nilpotent ⟨1, by simp⟩,
    fun a ha => (o.isUnit a ha).map q⟩
  have h' := hθ _ ((atChar ρ i T).map q) o' k
  rw [θ.val_map T _ q o o'] at h'
  have f (j) : ((atChar ρ i T).pull (Lev.mulTw h j)).zp T.zeta = (ρ.pull (globAt S T j / globAt S T i)).zp.taylor T.zeta := by
    have eg : (((ContinuousMonoidHom.id (S.Tor (n + 1))).coprod (globAt S T i)⁻¹).prod (.snd _ _)).comp (Lev.mulTw h j) =
        (globAt S T j / globAt S T i).prod (.id T.LevelClassGroup) := ContinuousMonoidHom.ext fun c => by
      simp [Lev.mulTw, globAt, h, div_eq_mul_inv]
    rw [atChar, Pt.pull_pull, eg, Pt.germ_pull_prod]
    exact Pt.taylor_mapCoeff ..
  have e3 : (∏ j, (((atChar ρ i T).map q).pull (Lev.mulTw h j)).zp T.zeta) ^ m = q ((coef T A T.zeta * others ρ i T) ^ m) := by
    simp only [Pt.map_pull, Pt.padicIntPoint_map, Pt.map_apply, ← map_prod, ← map_pow, f]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), div_self', KatzExpansion.pull_one_taylor]
    rfl
  rw [e3] at h'
  exact KatzExpansion.exists_unit_sub_mem (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top KatzExpansion.fib_le) h'

theorem exists_roots (P : Th.ComplexesTheorems) (hS : S.Large) (hρ : Th.IsPointOfSheet ρ) {w : Place p} (hw : w ∉ S) {φ : F.G} (hφ : w.IsFrob F.G φ)
    (hs : ∀ 𝔭 ∈ quots S ρ.centre, ¬ S.Collides 𝔭 w) : ∃ α : Fin (n + 1) → A, (∀ i, α i - 1 ∈ maximalIdeal A) ∧
      Th.hecke ρ (F.prime w) = ∏ i, (1 - Polynomial.C (α i * ρ.chr (S.glob i (S.toCl φ))) * Polynomial.X) := by
  classical
  have := hρ.near.seed.prime
  have k : ∀ a ∈ S.eis O (n + 1), (ρ.map (residue A)) a = 0 := fun a ha => (residue_eq_zero_iff _).2 (hρ.near.seed.eis_le ha)
  have hn : S.Near (ρ.map (residue A)) := ⟨by
    rw [(Ideal.map_eq_bot_iff_le_ker (ρ.map (residue A))).2 k]; exact complete_of_nilpotent IsNilpotent.zero, by rw [Pt.centre_map]; exact hρ.near.seed⟩
  have ho := P.on_map hS hρ hn
  have e := (P.atLevel hS n).hecke_map ρ (residue A) hρ.near ho w hw
  rw [P.hecke_sums hS ho (fun j a ha => k a (Lev.IU_le_eis_ideal j ha)) hw hφ] at e
  obtain ⟨h0, hd⟩ := (P.atLevel hS n).hecke_deg ρ hρ w hw
  obtain ⟨r, hr, hf⟩ := KatzExpansion.roots_of_residue hd h0 (fun j => residue A (ρ.chr (S.glob j (S.toCl φ)) : A))
    (fun a b h => by_contra fun ne => KatzExpansion.residue_chr_ne hw hφ hs ne h)
    (fun j => (residue_ne_zero_iff_isUnit _).2 (Units.isUnit _)) e.symm
  refine ⟨fun j => r j * ↑(ρ.chr (S.glob j (S.toCl φ)))⁻¹, fun j => ?_, ?_⟩
  · rw [← residue_eq_zero_iff, map_sub, map_mul, hr, ← map_mul, Units.mul_inv, map_one, sub_self]
  · simp only [mul_assoc, Units.inv_mul, mul_one]
    exact hf

theorem expand_euler (P : Th.ComplexesTheorems) (hS : S.Large) (hθ : Th.IsKatz θ) (hρ : Th.IsPointOfSheet ρ) (le : ρ.centre ≤ 𝔰) (hT : S.DeepLE T) {w : Place p}
    (hw : w ∉ T) (hd : w.IsDeep F.G) {φ : F.G} (hφ : w.IsFrob F.G φ) (hs : ∀ 𝔭 ∈ quots S ρ.centre, ¬ S.Collides 𝔭 w) {α : Fin (n + 1) → A}
    (h1 : ∀ i, α i - 1 ∈ maximalIdeal A)
    (hα : Th.hecke ρ (F.prime w) = ∏ i, (1 - Polynomial.C (α i * ρ.chr (S.glob i (S.toCl φ))) * Polynomial.X)) (i) :
    Associated (push A (Lev.lower (T := T.add w) fun _ => Or.inl) (expand θ ρ i (T.add w)))
      ((1 - algebraMap A _ (α i) * of A (T.toCl φ)) * expand θ ρ i T) := by
  classical
  have h : T ≤ T.add w := fun _ => Or.inl
  let ψ : (T.add w).LevelClassGroup →ₜ* T.LevelClassGroup := Lev.lower h
  have hwS : w ∉ S := fun m => hw (hT.le m)
  have e1 (V : F.Lev) : (atChar ρ i V).fst = ρ.map (algebraMap A _) := by
    rw [← Pt.germ_fst, atChar]
    simp only [Pt.fst, Pt.pull_pull]
    congr 1
    ext t <;> simp
  have eK : (atChar ρ i (T.add w)).map (push A ψ).toRingHom = (atChar ρ i T).pull (.prodMap (.id _) ψ) := by
    rw [atChar, ← Pt.map_pull, Pt.germ_push, atChar, Pt.pull_pull, Pt.pull_pull]
    congr 1
    refine ContinuousMonoidHom.ext fun t => ?_
    simp [ψ, globAt, hT.le, hT.le.trans h]
    change (S.glob i (Lev.lower _ t.2))⁻¹ = (S.glob i (Lev.lower _ (Lev.lower h t.2)))⁻¹
    rw [KatzExpansion.lower_lower]
  have e2 : ((atChar ρ i (T.add w)).map (push A ψ).toRingHom).fst = ρ.map (algebraMap A _) := by
    rw [Pt.fst, Pt.map_pull, ← Pt.fst, e1, Pt.map_map]
    exact congrArg (Pt.map ρ) (push A ψ).comp_algebraMap
  have hy : Th.IsPointOfSheet (atChar ρ i T).fst := by rw [e1]; exact P.on_map hS hρ (hρ.near.iwasawa _)
  have hk : Th.hecke (atChar ρ i T).fst (F.prime w) = (Th.hecke ρ (F.prime w)).map (algebraMap A _) := by
    rw [e1] at hy ⊢
    exact (P.atLevel hS n).hecke_map _ _ hρ.near hy w hwS
  have hc : (atChar ρ i T).fst.centre ≤ 𝔰 := by rw [e1, Pt.centre_map]; exact le
  have E := hθ.euler T hT w hw hd φ hφ (atChar ρ i T) hy hc
  rw [← eK] at E
  change Associated ((push A ψ).toRingHom (θ.val (T.add w) (atChar ρ i (T.add w)))) _
  rw [← θ.val_map (T.add w) _ (push A ψ).toRingHom (e1 _ ▸ KatzExpansion.over_map hρ.near le _) (e2 ▸ KatzExpansion.over_map hρ.near le _),
    show θ.val (T.add w) _ = _ from E, hk, hα]
  refine Associated.mul_right ?_ _
  have es : ((atChar ρ i T).snd.chr (T.toCl φ) : Iwasawa A T.LevelClassGroup) =
      algebraMap A _ (↑(ρ.chr (S.glob i (S.toCl φ)))⁻¹ : A) * of A (T.toCl φ) := by
    rw [Pt.snd, atChar, Pt.pull_pull, Pt.chr_pull, Pt.coe_chr, Pt.germ_of]
    simp [globAt, hT.le]
    change algebraMap A _ ↑(ρ.chr (S.glob i (Lev.lower hT.le (T.toCl φ)))⁻¹) * _ = _
    rw [Lev.Sd.lower_toCl, map_inv]
  simp only [Polynomial.map_prod, Polynomial.eval_prod, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, es]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  refine (associated_mul_unit_left _ _ (IsUnit.prod_iff.2 fun k hk => ?_)).trans (.of_eq ?_)
  · rw [Iwasawa.isUnit_iff, ← residue_ne_zero_iff_isUnit]
    simp only [map_sub, map_one, map_mul, aug_of, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
    have a1 : residue A (α k) = 1 := by rw [← sub_eq_zero, ← map_one (residue A), ← map_sub, residue_eq_zero_iff]; exact h1 k
    rw [a1, one_mul, mul_one, sub_ne_zero]
    intro c
    refine KatzExpansion.residue_chr_ne hwS hφ hs (Finset.ne_of_mem_erase hk) ?_
    have := congrArg (· * residue A (ρ.chr (S.glob i (S.toCl φ)) : A)) c
    simpa [mul_assoc, ← map_mul] using this.symm
  · rw [← mul_assoc, ← map_mul, mul_assoc, Units.mul_inv, mul_one]

theorem isSystem_expand (P : Th.ComplexesTheorems) (hS : S.Large) (hθ : Th.IsKatz θ) (hρ : Th.IsPointOfSheet ρ) (le : ρ.centre ≤ 𝔰) (i) :
    IsSystem S (quots S ρ.centre) (others ρ i) 1 (expand θ ρ i) := by
  refine ⟨one_pos, fun T hT => (reduces_of_isKatz hθ hT.1).expand hρ.near le i, fun T hT w hw hV φ hφ => ?_⟩
  have hwS : w ∉ S := fun m => hw (hT.1.le m)
  have hm : w ∈ T.add w := .inr (Place.mem_prime_self _ _)
  have hs : ∀ 𝔭 ∈ quots S ρ.centre, ¬ S.Collides 𝔭 w := fun 𝔭 h => hV.2 𝔭 h w hm hwS
  obtain ⟨α, h1, hα⟩ := exists_roots P hS hρ hwS hφ hs
  refine ⟨_, expand_euler P hS hθ hρ le hT.1 hw (hV.1.deep w hm hwS) hφ hs h1 hα i, ?_⟩
  rw [pow_one, show ∀ a x : Iwasawa A T.LevelClassGroup, 1 - a * x - (1 - x) = -((a - 1) * x) from fun a x => by ring, neg_mem_iff]
  refine Ideal.mul_mem_right _ _ (Ideal.mem_sup_left ?_)
  rw [← map_one (algebraMap A (Iwasawa A T.LevelClassGroup)), ← map_sub]
  exact Ideal.mem_map_of_mem _ (h1 i)

variable (T) in
def addInv (N : ℕ) : T.Tor (N + 1) →ₜ* T.Tor N × T.LevelClassGroup where
  toFun t := (Fin.init t, (T.art (t (Fin.last N)))⁻¹)
  map_one' := Prod.ext rfl (by simp)
  map_mul' a b := Prod.ext rfl (by simp [mul_comm])
  continuous_toFun := by fun_prop

variable {R : Type} [CommRing R] [IsLocalRing R] {y : Pt O (T.Tor (n + 1) × T.LevelClassGroup) R}

theorem near_addInv (hT : T.HasSplitArtinAndInjectiveUnits) (hy : T.Near y.fst) (i) (hl : T.IsLink (y.pull (Lev.mulTw le_rfl i)).zp.centre)
    (hu : ∀ k ≠ i, IsUnit ((y.pull (Lev.mulTw le_rfl k)).zp T.zeta)) : T.Near (y.pull (addInv T _)) ∧
    ∀ ψ, T.IsTransverse (T.ratios y.fst.centre) ψ → IsUnit ((y.pull (Lev.mulTw le_rfl i)).zp (T.zetaDifferential ψ)) →
      T.IsTransverse (T.ratios (y.pull (addInv T _)).centre) ψ := by
  classical
  have et : (y.pull (addInv T (n + 1))).pull (T.trunc (n + 1)) = y.fst := by
    rw [Pt.pull_pull]
    exact congrArg (Pt.pull y) (ContinuousMonoidHom.ext fun t => by
      change (Fin.init (α := fun _ => T.H) (Fin.snoc t 1), (T.art ((Fin.snoc t 1 : Fin (n + 1 + 1) → T.H) (Fin.last _)))⁻¹) = (t, 1)
      simp)
  have hL : T.GlobalCharacterIdeal O (Fin.last (n + 1)) ≤ RingHom.ker (y.pull (addInv T (n + 1))) := Lev.IU_le_ker_iff.2 fun a ha => by
    have i0 : Fin.init (T.emb (Fin.last (n + 1)) a) = (1 : T.Tor (n + 1)) := funext fun j => by
      simp [Fin.init, Lev.Sd.emb_apply, (Fin.castSucc_lt_last j).ne]
    rw [Pt.chr_pull, show addInv T (n + 1) (T.emb (Fin.last (n + 1)) a) = 1 from
      Prod.ext i0 (by change (T.art (T.emb (Fin.last (n + 1)) a (Fin.last _)))⁻¹ = 1; simp [Lev.Sd.emb_apply, T.mem_U.1 ha]), map_one]
  have le : (T.eis O (n + 2)).map (y.pull (addInv T (n + 1))) ≤ (T.eis O (n + 1)).map y.fst := by
    rw [Lev.eis_succ, Ideal.map_sup, (Ideal.map_eq_bot_iff_le_ker _).2 hL, sup_bot_eq, ← et]
    exact (Ideal.map_map _ _).le
  have r0 (a b : Fin (n + 1)) : T.ratios (y.pull (addInv T (n + 1))).centre a.castSucc b.castSucc = T.ratios y.fst.centre a b := by
    rw [← Lev.ratios_trunc, ← Pt.centre_pull, et]
  have r1 (a : Fin (n + 1)) :
      T.ratios (y.pull (addInv T (n + 1))).centre a.castSucc (Fin.last _) = (y.pull (Lev.mulTw le_rfl a)).zp.centre := by
    have := hy.pComplete
    rw [Lev.ratios, ← KatzExpansion.centre_pull_eq_comap, Pt.pull_pull]
    congr 3
    refine ContinuousMonoidHom.ext fun c => Prod.ext (funext fun j => ?_) ?_
    · change (T.emb a.castSucc (T.sec c) / T.emb (Fin.last (n + 1)) (T.sec c) : Fin (n + 1 + 1) → T.H) j.castSucc = T.emb a (T.sec (Lev.lower le_rfl c)) j
      simp [Lev.Sd.emb_apply, KatzExpansion.lower_self, (Fin.castSucc_lt_last j).ne]
    · change (T.art ((T.emb a.castSucc (T.sec c) / T.emb (Fin.last (n + 1)) (T.sec c) : Fin (n + 1 + 1) → T.H) (Fin.last _)))⁻¹ = c
      simp [Lev.Sd.emb_apply, hT.artin_section, (Fin.castSucc_lt_last a).ne']
  have one (k) (h : T.zeta ∈ (y.pull (Lev.mulTw le_rfl k)).zp.centre) : k = i := by_contra fun ne => h (hu k ne)
  refine ⟨hy.of_le le fun j hj => ?_, fun ψ hψ hz a b hab z => ?_⟩
  · induction j using Fin.lastCases with
    | last =>
      refine ⟨i.castSucc, Fin.castSucc_lt_last i, by rwa [r1], fun k hk z => ?_⟩
      obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2 hk.ne
      rw [r1] at z
      rw [one k z]
    | cast j =>
      obtain ⟨a, lt, l, u⟩ := hy.seed.seed j hj
      refine ⟨a.castSucc, lt, by rwa [r0], fun k hk z => ?_⟩
      obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt hk)
      rw [r0] at z
      rw [u k hk z]
  · obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt hab)
    induction b using Fin.lastCases with
    | last =>
      rw [r1] at z ⊢
      obtain rfl := one a z
      exact fun m => m hz
    | cast b => rw [r0] at z ⊢; exact hψ a b hab z

theorem sheet_addInv (P : Th.ComplexesTheorems) (hS : S.Large) (hT : T.Large) (hθ : Th.IsKatz θ) (hy : Th.IsPointOfSheet y.fst) (hu : T.Unr S y.fst)
    (ht : tors O _ ≤ RingHom.ker y.snd) (hn : T.Near (y.pull (addInv T _))) {y₀} (e : y₀ = y.pull ((S.toTor T _ le_rfl).prodMap (.id _)))
    (h₀ : Th.IsPointOfSheet y₀.fst) (le : y₀.fst.centre ≤ 𝔰) (hr : S.IsRegularPt y₀.fst.centre) (hA : Adm S (quots S y₀.fst.centre) T) :
    Th.sheet (y.pull (addInv T _)) =
      Ideal.span {θ.val T y₀, T.int (θ.val T ((y₀.germ T.LevelClassGroup).pull ((ContinuousMonoidHom.id _).prod (.snd _ _)))) F.dε} := by
  classical
  have et : (y.pull (addInv T (n + 1))).pull (T.trunc (n + 1)) = y.fst := by
    rw [Pt.pull_pull]
    exact congrArg (Pt.pull y) (ContinuousMonoidHom.ext fun t => by
      change (Fin.init (α := fun _ => T.H) (Fin.snoc t 1), (T.art ((Fin.snoc t 1 : Fin (n + 1 + 1) → T.H) (Fin.last _)))⁻¹) = (t, 1)
      simp)
  have e0 : y₀.fst = y.fst.pull (S.toTor T (n + 1) le_rfl) := by
    subst e
    simp only [Pt.fst, Pt.pull_pull]
    exact congrArg (Pt.pull y) (ContinuousMonoidHom.ext fun t => by simp)
  have hL : T.GlobalCharacterIdeal O (Fin.last (n + 1)) ≤ RingHom.ker (y.pull (addInv T (n + 1))) := Lev.IU_le_ker_iff.2 fun a ha => by
    have i0 : Fin.init (T.emb (Fin.last (n + 1)) a) = (1 : T.Tor (n + 1)) := funext fun j => by
      simp [Fin.init, Lev.Sd.emb_apply, (Fin.castSucc_lt_last j).ne]
    rw [Pt.chr_pull, show addInv T (n + 1) (T.emb (Fin.last (n + 1)) a) = 1 from
      Prod.ext i0 (by change (T.art (T.emb (Fin.last (n + 1)) a (Fin.last _)))⁻¹ = 1; simp [Lev.Sd.emb_apply, T.mem_U.1 ha]), map_one]
  have hf : tors O (T.Tor (n + 1)) ≤ RingHom.ker y.fst := by
    rw [← Ideal.map_eq_bot_iff_le_ker, ← le_bot_iff, ← hy.eq_bot]
    exact le_sup_right.trans (P.le_sheet hT hy.near)
  have hz : tors O (T.Tor (n + 2)) ≤ RingHom.ker (y.pull (addInv T (n + 1))) := (Pt.augIdeal_le_ker _).2 fun t ht' => by
    have ht'' : IsOfFinOrder t := ht'
    have m1 := ((addInv T (n + 1)).toMonoidHom.isOfFinOrder ht'')
    have a1 := (Pt.augIdeal_le_ker _).1 hf (addInv T (n + 1) t).1 ((MonoidHom.fst (T.Tor (n + 1)) T.LevelClassGroup).isOfFinOrder m1 :)
    have a2 := (Pt.augIdeal_le_ker _).1 ht (addInv T (n + 1) t).2 ((MonoidHom.snd (T.Tor (n + 1)) T.LevelClassGroup).isOfFinOrder m1 :)
    rw [Pt.chr_pull] at a1 a2 ⊢
    calc y.chr (addInv T (n + 1) t) = y.chr ((addInv T (n + 1) t).1, 1) * y.chr (1, (addInv T (n + 1) t).2) := by simp [← map_mul]
      _ = 1 := by
        rw [show y.chr ((addInv T (n + 1) t).1, 1) = 1 from a1, show y.chr (1, (addInv T (n + 1) t).2) = 1 from a2, one_mul]
  have := h₀.near.seed.prime
  have reg : T.IsRegularPt y.fst.centre := by
    rw [KatzExpansion.centre_eq_upSeed (P.hypU hS) hA.1.le hy.near.seed.eis_le hu, ← e0]
    exact isRegularPt_up (P.hypU hS) (P.hypU hT) hA.1.le h₀.near.seed.eis_le hr hA.2
  rw [P.cut hS hθ T hA.1 hT _ hn (sup_le hL hz) y.fst et.symm y₀.fst e0 hy hu h₀ le (.inr ⟨reg, hr⟩)]
  have eD : (y₀.germ T.LevelClassGroup).pull ((ContinuousMonoidHom.id _).prod (.snd _ _)) =
      ((y.pull (addInv T (n + 1))).germ T.LevelClassGroup).pull (S.divTw T (n + 1)) := by
    subst e
    rw [Pt.germ_pull, Pt.germ_pull, Pt.pull_pull, Pt.pull_pull]
    congr 1
    refine ContinuousMonoidHom.ext fun x => Prod.ext (Prod.ext (funext fun j => ?_) ?_) rfl
    · change S.toTor T (n + 1) le_rfl x.1 j = ((Fin.snoc (S.toTor T (n + 1) le_rfl x.1) 1 : Fin (n + 1 + 1) → T.H) *
        (T.emb (Fin.last (n + 1)) (T.sec x.2))⁻¹) j.castSucc
      simp [Lev.Sd.emb_apply, (Fin.castSucc_lt_last j).ne]
    · change x.2 = (T.art (((Fin.snoc (S.toTor T (n + 1) le_rfl x.1) 1 : Fin (n + 1 + 1) → T.H) *
        (T.emb (Fin.last (n + 1)) (T.sec x.2))⁻¹) (Fin.last _)))⁻¹
      simp [Lev.Sd.emb_apply, (P.hypU hT).artin_section]
  have eF : ((y₀.germ T.LevelClassGroup).pull ((ContinuousMonoidHom.id _).prod (.snd _ _))).fst = y₀.fst.map (algebraMap R _) := by
    rw [Pt.fst, Pt.fst, ← Pt.map_pull, ← Pt.germ_fst, Pt.fst, Pt.pull_pull, Pt.pull_pull]
    congr 1
  have eA : ((y₀.germ T.LevelClassGroup).pull ((ContinuousMonoidHom.id _).prod (.snd _ _))).map (aug R T.LevelClassGroup).toRingHom = y₀ := by
    rw [← Pt.map_pull, Pt.germ_aug, Pt.pull_pull]
    exact Pt.pull_id _
  have := h₀.near.pComplete
  have v := θ.val_map T _ (aug R T.LevelClassGroup).toRingHom (eF ▸ KatzExpansion.over_map h₀.near le _) (by
    rw [eA]; exact ⟨h₀.near.complete, fun a ha => not_not.1 fun h => ha (le h)⟩)
  rw [eA] at v
  rw [Lev.BoundedMeasures.L, ← eD, v]
  rfl

end ArtinAllFields.BaseChange₃
