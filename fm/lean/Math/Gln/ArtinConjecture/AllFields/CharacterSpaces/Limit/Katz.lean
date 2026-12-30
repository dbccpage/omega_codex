import Gln.ArtinConjecture.AllFields.CharacterSpaces.Limit.Germ
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Limit.Stalk
noncomputable section
namespace ArtinAllFields.AdicCompletionLimits
open ArtinSoluble Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {O B R R' : Type}
  [CommRing O] [IsCoef p O] [CommRing B] [CommRing R] [CommRing R'] [IsLocalRing R] [IsLocalRing R'] {D : Ends E O}

theorem fst_map {Γ Δ R : Type} [CommRing R] [CommGroup Γ] [TopologicalSpace Γ] [CommGroup Δ] [TopologicalSpace Δ] (y : Pt O (Γ × Δ) B) (g : B →+* R) :
    (y.map g).fst = y.fst.map g := rfl

theorem fst_prodMap {Γ Δ Γ' Δ' : Type} [CommGroup Γ] [TopologicalSpace Γ] [CommGroup Δ] [TopologicalSpace Δ] [CommGroup Γ'] [TopologicalSpace Γ']
    [CommGroup Δ'] [TopologicalSpace Δ'] (y : Pt O (Γ × Δ) B) (φ : Γ' →ₜ* Γ) (ψ : Δ' →ₜ* Δ) : (y.pull (φ.prodMap ψ)).fst = y.fst.pull φ := by
  simp only [Pt.fst, Pt.pull_pull]
  exact congrArg _ (ContinuousMonoidHom.ext fun a => Prod.ext rfl (map_one ψ))

section
variable {𝔰 : Ideal (S.𝔸 O N)} (θ θ' : S.BoundedMeasures 𝔰) {y : Pt O (S.Tor N × T.LevelClassGroup) R}

theorem val_near {x} (e : y.fst = x) (h : S.Near x) (le : x.centre ≤ 𝔰) {g : R →+* R'} (h' : S.Near (x.map g)) : θ.val T (y.map g) = g (θ.val T y) := by
  subst e; exact θ.val_map T y g (over_of_near h le) (over_of_near h' ((Pt.centre_map_le _ g).trans le))

variable (D) in
def Agree : Prop := ∀ ⦃T : F.Lev⦄ ⦃R : Type⦄ [CommRing R] [IsLocalRing R] (y : Pt O (S.Tor N × T.LevelClassGroup) R),
  S.Near y.fst → y.fst.centre ≤ 𝔰 → θ'.val T y - θ.val T y ∈ D.theory.T y.fst
variable {θ θ'}

theorem Agree.eq (A : Agree D θ θ') {x} (e : y.fst = x) (h : IsPointOfTheory D x) (le : x.centre ≤ 𝔰) : θ'.val T y = θ.val T y := by
  subst e; exact sub_eq_zero.1 (h.2.le (A y h.1 le))

variable (h : D.AtLevel S N)
include h

theorem Agree.L (A : Agree D θ θ') {x : Pt O (T.Tor (N + 1)) R} {ρ} (hρ : S.Near ρ) (e : ρ = (x.pull (T.trunc N)).pull (S.toTor T N le_rfl))
    (le : ρ.centre ≤ 𝔰) : θ'.L x - θ.L x ∈ (D.theory.T ρ).map (algebraMap R _) := by
  have := hρ.pComplete
  have k := A ((x.germ T.LevelClassGroup).pull (S.divTw T N))
  rw [BoundedMeasures.fst_germ_divTw, ← e, T_map h hρ (hρ.iwasawa _)] at k
  exact k (hρ.iwasawa _) ((Pt.centre_map_le _ _).trans le)

theorem exists_glue (h𝔰 : S.IsSeedPt 𝔰) [𝔰.IsPrime] (I : Ideal (S.𝔸 O N)) (a : Iwasawa O (S.Tor N × T.LevelClassGroup))
    (H : ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsArtinianRing R] (y : Pt O (S.Tor N × T.LevelClassGroup) R),
      D.IsPointOfLocus D.e₀ y.fst → y.fst.centre ≤ 𝔰 → I ≤ RingHom.ker y.fst → θ.val T y = y a) :
    ∃ f, IsNat (S.eis O N) 𝔰.primeCompl f ∧ ∀ (R : Type) [CommRing R] (y : Pt O (S.Tor N × T.LevelClassGroup) R), S.Over 𝔰 y.fst →
      f R y - y a ∈ I.map y.fst ∧ ∀ [IsLocalRing R], S.Near y.fst → f R y - θ.val T y ∈ D.theory.T y.fst := by
  obtain ⟨C, _, v, hv, ov, lift⟩ := BoundedMeasures.exists_pair 𝔰 T
  obtain ⟨B, _, _, _, u, hu, rfl⟩ := exists_univ h𝔰
  obtain ⟨j, e⟩ := hu.lift ov
  have nat : IsNat (S.eis O N) u.centre.primeCompl fun _ _ y => θ.val T y - y a := fun _ _ _ _ y g h h' =>
    (congrArg (· - g (y a)) (θ.isNat T y g h h')).trans (map_sub g _ _).symm
  have m := nat.mem_of_germ hu.isAdicCompletion (J := D.theory.T u ⊔ I.map u) (fun A _ _ _ q _ z => by
    have := (near_map hu.near q).pComplete
    have n := (near_map hu.near q).iwasawa T.LevelClassGroup
    rw [← Ideal.map_eq_bot_iff_le_ker, Ideal.map_sup, sup_eq_bot_iff, ← T_map h hu.near (near_map hu.near q), ← ideal_map, Ideal.map_eq_bot_iff_le_ker] at z
    refine sub_eq_zero.2 (eq_of_artinian_localHom fun A' _ _ _ r _ => ?_)
    rw [← val_near θ (Pt.germ_fst _) n (by rw [Pt.centre_map, Pt.centre_map]) (near_map n r)]
    refine H _ _ ?_ ?_ ?_ <;> rw [fst_map, Pt.germ_fst]
    · exact (IsPointOfTheory.map h ⟨near_map hu.near q, z.1⟩ n).art h r
    · rw [Pt.centre_map, Pt.centre_map, Pt.centre_map]
    · exact ker_up (ker_up z.2 _) _) (over_iff.1 ov) e
  rw [Ideal.map_sup, ← ideal_map, ← e] at m
  obtain ⟨t, ht, s, hs, m⟩ := Submodule.mem_sup.1 m
  obtain ⟨f, hf, fv⟩ := exists_isNat hv (s + v a)
  refine ⟨f, hf, fun R _ y hy => ?_⟩
  obtain ⟨g, rfl⟩ := lift R y hy
  rw [hf v g (over_iff.1 ov) (over_iff.1 hy), θ.val_map T v g ov hy, fv, Pt.map_apply, ← map_sub, ← map_sub, add_sub_cancel_right, fst_map, ideal_map]
  refine ⟨Ideal.mem_map_of_mem g hs, fun n => ?_⟩
  rw [e, Pt.map_map] at n ⊢
  rw [T_map h hu.near n, ← Ideal.map_map, show s + v a - θ.val T v = -t by linear_combination m]
  exact Ideal.mem_map_of_mem g (neg_mem ht)

theorem exists_agree (hθ : D.IsKatz θ) : ∃ θ', Agree D θ θ' ∧
    ∀ T (d : S.DeepLE T), ∃ c : (Iwasawa O (S.Tor N × T.LevelClassGroup))ˣ, ∀ {R : Type} [CommRing R] (y : Pt O (S.Tor N × T.LevelClassGroup) R),
      S.Over 𝔰 y.fst → θ'.val T y - y c * ∏ i, (y.pull (mulTw d.le i)).zp T.zeta ∈ (⨆ i, S.GlobalCharacterIdeal O i).map y.fst := by
  classical
  have := hθ.seed.prime
  choose c hc using hθ.reduce
  choose f hf H using fun T (d : S.DeepLE T) => exists_glue (θ := θ) h hθ.seed (⨆ i, S.GlobalCharacterIdeal O i) ((c T d).1 * ∏ i : Fin N, ((Pt.univ O _).pull (mulTw d.le i)).zp T.zeta)
    fun R _ _ _ y o le z => by rw [map_mul, map_prod]; exact hc T d y o le (iSup_le_iff.1 z)
  refine ⟨.ofNat (fun T => if d : S.DeepLE T then f T d else fun _ _ y => θ.val T y) fun T => by split; exacts [hf _ _, θ.isNat T],
    fun T R _ _ y n le => ?_, fun T d => ⟨c T d, fun y o => ?_⟩⟩
  · by_cases d : S.DeepLE T
    · simpa only [BoundedMeasures.ofNat, dif_pos d] using (H T d R y (over_of_near n le)).2 n
    · simp only [BoundedMeasures.ofNat, dif_neg d, sub_self, zero_mem]
  · have := (H T d _ y o).1
    rw [map_mul, map_prod] at this
    simp only [BoundedMeasures.ofNat, dif_pos d]; exact this

theorem Agree.euler (A : Agree D θ θ') (hθ : D.IsKatz θ) (d : S.DeepLE T) {w : Place p} (hT : w ∉ T) (dw : w.IsDeep F.G) {φ : F.G} (hφ : w.IsFrob F.G φ)
    (hy : IsPointOfTheory D y.fst) (le : y.fst.centre ≤ 𝔰) (l : T ≤ T.add w) :
    θ'.val (T.add w) (y.pull (.prodMap (.id _) (lower l))) = (D.theory.hecke y.fst (F.prime w)).eval (y.snd.chr (T.toCl φ) : R) * θ'.val T y := by
  have hw : w ∉ S := fun m => hT (d.le m)
  rw [A.eq rfl hy le, A.eq ((fst_prodMap ..).trans (Pt.pull_id _)) hy le]
  obtain ⟨B, _, _, _, u, g, _, i, hu, rfl⟩ := exists_sub_pull hy.1
  rw [fst_map] at hy le ⊢
  rw [Pt.centre_map] at le
  have o := isPointOfTheory_of_map h hu i hy
  have e := (fst_prodMap u _ (lower l)).trans (Pt.pull_id _)
  rw [Pt.map_pull, val_near θ e hu le hy.1, val_near θ rfl hu le hy.1, hecke_map h hu hy hw, Pt.snd, Pt.map_pull, Pt.coe_chr_map, Polynomial.eval_map_apply, ← map_mul]
  refine congrArg g (eq_of_artinian_localHom fun C _ _ _ q _ => ?_)
  rw [map_mul, ← Polynomial.eval_map_apply, ← o.hecke h q hw, ← val_near θ e hu le (near_map hu q), ← val_near θ rfl hu le (near_map hu q)]
  exact hθ.euler T d w hT dw φ hφ (u.map q) (o.art h q) ((u.fst.centre_map_le q).trans le)
end

variable (P : D.PartI) (hS : S.Large)
include P hS

theorem on_trunc {x : Pt O (S.Tor (n + 1 + 1)) R} (hx : D.theory.IsPointOfSheet x) (z : S.GlobalCharacterIdeal O (Fin.last _) ≤ RingHom.ker x) : D.theory.IsPointOfSheet (x.pull (S.trunc _)) :=
  ⟨hx.1.trunc, le_bot_iff.1 ((sheet_trunc_le P hS hx).trans ((Ideal.map_eq_bot_iff_le_ker x).2 z).le)⟩

variable {𝔰 : Ideal (S.𝔸 O (n + 1))} {θ θ' : S.BoundedMeasures 𝔰}

theorem law (hθ : D.IsKatz θ) {x : Pt O (S.Tor (n + 1 + 1)) R} (hx : IsPointOfTheory D x) (le : (x.pull (S.trunc _)).centre ≤ 𝔰) {a b} (ha : a ∈ S.U) (hb : b ∈ S.U) :
    x (S.u O _ a) * S.der (θ.L x) (S.kummerClass b) - x (S.u O _ b) * S.der (θ.L x) (S.kummerClass a) ∈
      (Ideal.span {(p : R)} ⊔ (S.GlobalCharacterIdeal O (Fin.last _)).map x) * (S.GlobalCharacterIdeal O (Fin.last _)).map x := by
  have h := P.atLevel hS (n + 1)
  obtain ⟨B, _, _, _, u, g, _, i, hu, rfl⟩ := exists_sub hx.1
  rw [Pt.map_pull, Pt.centre_map] at le
  have nat {R : Type} [CommRing R] [IsLocalRing R] {g : B →+* R} (hg : S.Near (u.map g)) {a} (ha : a ∈ S.U) :
      S.der (θ.L (u.map g)) (S.kummerClass a) = g (S.der (θ.L u) (S.kummerClass a)) := by
    have := hu.pComplete
    have := hg.pComplete
    rw [θ.map_L hu hg le]
    exact (map_int _ (isFn_val (BaseChange₃.isKummer_kummerClass_of_hypU (BaseChange₃.hypU_of_full hS.toFull) ha).1) g).symm
  have sp {R : Type} [CommRing R] (g : B →+* R) : Ideal.span {(p : R)} = (Ideal.span {(p : B)}).map g := by rw [Ideal.map_span, Set.image_singleton, map_natCast]
  rw [nat hx.1 ha, nat hx.1 hb, sp g, ideal_map, ← Ideal.map_sup, ← Ideal.map_mul, Pt.map_apply, Pt.map_apply, ← map_mul, ← map_mul, ← map_sub]
  refine Ideal.mem_map_of_mem g (mem_of_forall_artinian_map_eq_zero₂ fun C _ _ _ q _ z => ((Ideal.map_eq_bot_iff_le_ker q).2 z).le ?_)
  have := hθ.law _ ((isPointOfTheory_of_map h hu i hx).art h q) (by rwa [Pt.map_pull, Pt.centre_map]) a ha b hb
  rwa [nat (near_map hu q) ha, nat (near_map hu q) hb, sp q, ideal_map, ← Ideal.map_sup, ← Ideal.map_mul, Pt.map_apply, Pt.map_apply,
    ← map_mul, ← map_mul, ← map_sub] at this

theorem exists_katz (hθ : D.IsKatz θ) : ∃ θ', D.theory.IsKatz θ' ∧ Agree D θ θ' := by
  have h := P.atLevel hS n
  have uS := BaseChange₃.hypU_of_full hS.toFull
  obtain ⟨θ', A, red⟩ := exists_agree h hθ
  refine ⟨θ', { seed := hθ.seed, reduce := red, euler := ?_, cut := ?_, law := ?_ }, A⟩
  · exact fun T d w hw dw φ hφ R _ _ y hy le => A.euler h hθ d hw dw hφ (onT h hy) le _
  · intro T d hT R _ _ x hx z ρ e ρ₀ e₀ hρ un h₀ le reg
    have := hx.pComplete
    obtain ⟨η, hη⟩ := (P.atLevel hT n).exists_katz _ hρ.1.seed
    have a := associated_L P hS hT uS (BaseChange₃.hypU_of_full hT.toFull) d hθ hη hx (le_sup_left.trans z) e e₀ (onT (P.atLevel hT n) hρ) un (onT h h₀) le le_rfl reg
    subst e
    have l := A.L h h₀.1 e₀ le
    rw [(onT h h₀).2, Ideal.map_bot, Ideal.mem_bot, sub_eq_zero] at l
    have s := sheet_sup_globalCharacterIdeal_of_near P hT hx hη le_rfl
    rw [hρ.2, (Ideal.map_eq_bot_iff_le_ker x).2 z, (Ideal.map_eq_bot_iff_le_ker x).2 (le_sup_left.trans z), sup_bot_eq, sup_bot_eq, bot_sup_eq] at s
    rw [s, l]
    exact (span_pair_le a.dvd).antisymm (span_pair_le a.symm.dvd)
  · intro R _ _ x hx le a ha b hb
    have := hx.1.pComplete
    have l := Ideal.map_mono ((T_le_sheet h hx.1.trunc).trans (sheet_trunc_le P hS hx)) (A.L h (x := x) hx.1.trunc (by rw [toTor_self, Pt.pull_id]) le)
    have k {a b} (ha : a ∈ S.U) (hb : b ∈ S.U) : (S.der (θ'.L x) (S.kummerClass b) - S.der (θ.L x) (S.kummerClass b)) * x (S.u O _ a) ∈
        (Ideal.span {(p : R)} ⊔ (S.GlobalCharacterIdeal O (Fin.last _)).map x) * (S.GlobalCharacterIdeal O (Fin.last _)).map x :=
      Ideal.mul_mem_mul (Ideal.mem_sup_right (Ideal.Quotient.eq.1 (Sheet.int_congr l (isFn_val (BaseChange₃.isKummer_kummerClass_of_hypU uS hb).1))))
        (Ideal.mem_map_of_mem x (Ideal.subset_span ⟨_, ⟨a, ha, rfl⟩, rfl⟩))
    convert add_mem (law P hS hθ (onT (P.atLevel hS _) hx) le ha hb) (sub_mem (k ha hb) (k hb ha)) using 1
    ring

theorem Agree.associated (A : Agree D θ θ') {m : ℕ} {ψ : S.LevelClassGroup →ₜ* S.LevelClassGroup} {φ : S.Tor m →ₜ* S.Tor (n + 1)} {η η' : S.BoundedMeasures (𝔰.comap (push O φ))} (A' : Agree D η η')
    (hφ : ∀ (B : Type) [CommRing B] [IsLocalRing B] (x : Pt O _ B), S.Near x → IsAdicComplete ((S.eis O m).map (x.pull φ)) B)
    (a : Iwasawa O (S.Tor (n + 1) × S.LevelClassGroup)) {I : Ideal (S.𝔸 O (n + 1))}
    (H : ∀ {R : Type} [CommRing R] [IsLocalRing R] [IsArtinianRing R] (y : Pt O (S.Tor (n + 1) × S.LevelClassGroup) R), D.IsPointOfLocus D.e₀ y.fst → y.fst.centre ≤ 𝔰 →
      I ≤ RingHom.ker y.fst → Associated (θ.val S y) (η.val S (y.pull (φ.prodMap ψ)) * y a))
    {y : Pt O (S.Tor (n + 1) × S.LevelClassGroup) R} (hy : IsPointOfTheory D y.fst) (hy' : IsPointOfTheory D (y.fst.pull φ)) (le : y.fst.centre ≤ 𝔰) (z : I ≤ RingHom.ker y.fst) :
    Associated (θ'.val S y) (η'.val S (y.pull (φ.prodMap ψ)) * y a) := by
  have h := P.atLevel hS n
  have le' := (y.fst.centre_pull φ).trans_le (Ideal.comap_mono le)
  rw [A.eq rfl hy le, A'.eq (fst_prodMap ..) hy' le']
  obtain ⟨B, _, _, _, u, g, _, i, hu, rfl⟩ := exists_sub_pull hy.1
  rw [fst_map] at hy le hy' le' z
  rw [Pt.map_pull] at hy' le'
  rw [Pt.centre_map] at le le'
  have hu' : S.Near (u.fst.pull φ) := ⟨hφ B _ hu, by rw [← Pt.centre_map _ g]; exact hy'.1.2⟩
  rw [Pt.map_pull, val_near θ rfl hu le hy.1, val_near η (fst_prodMap ..) hu' le' hy'.1, Pt.map_apply, ← map_mul]
  refine Associated.map g (associated_of_artinian_localHom fun C _ _ _ q _ => ?_)
  rw [map_mul, ← val_near θ rfl hu le (near_map hu q), ← val_near η (fst_prodMap ..) hu' le' (near_map hu' q)]
  exact H (u.map q) ((isPointOfTheory_of_map h hu i hy).art h q) ((u.fst.centre_map_le q).trans le) (ker_up (ker_down i z) q)

theorem link_le {x : Pt O (S.Tor (n + 1)) R} (hx : S.Near x) {K : Ideal R} (hK : ∀ i, (S.GlobalCharacterIdeal O i).map x ≤ K) (le : D.theory.sheet x ≤ K) :
    (S.linkIdeal x.centre).map x ≤ K := by
  refine Sheet.map_linkIdeal_le.2 fun i j l z => ?_
  induction n with
  | zero => omega
  | succ n ih =>
    have := hx.pComplete
    obtain ⟨θ, hθ⟩ := (P.atLevel hS n).exists_katz _ hx.trunc.seed
    have s := (sheet_sup_globalCharacterIdeal_of_near P hS hx hθ le_rfl).ge.trans (sup_le le (hK _))
    rw [sup_le_iff, sup_le_iff, Ideal.span_le, Set.pair_subset_iff] at s
    induction j using Fin.lastCases with
    | last =>
      obtain ⟨θ', hθ', A⟩ := exists_katz P hS hθ
      obtain ⟨c, hc⟩ := Sheet.exists_L_eq hθ' hx le_rfl l z fun _ => hK _
      have m := sub_mem hc (Ideal.map_mono ((T_le_sheet (P.atLevel hS n) hx.trunc).trans s.1.1)
        (A.L (P.atLevel hS n) (x := x) hx.trunc (by rw [toTor_self, Pt.pull_id]) le_rfl))
      rw [sub_sub_sub_cancel_left] at m
      exact (Sheet.pair_mem_iff m).1 s.2
    | cast j =>
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt l)
      rw [← Sheet.rat_trunc]
      exact ih hx.trunc (fun k => (Sheet.map_globalCharacterIdeal_trunc x k).trans_le (hK _)) s.1.1 i j l (by rwa [Sheet.mem_ratios, Sheet.rat_trunc])

theorem IsAut.nearby {g : 𝔾 p} (G : IsAut S g) (h𝔰 : S.IsSeedPt 𝔰) (h𝔰' : S.IsSeedPt (𝔰.comap (push O (torMap _ G.onH))))
    {x : Pt O (S.Tor (n + 1)) R} (hx : D.theory.IsPointOfSheet x) (le : x.centre ≤ 𝔰) : S.IsSeedPt (x.pull (torMap _ G.onH)).centre := by
  have h := P.atLevel hS n
  obtain ⟨B, _, _, _, u, hu, rfl⟩ := exists_univ h𝔰
  obtain ⟨k, rfl⟩ := hu.lift (over_of_near hx.1 le)
  have hu' : S.Near (u.pull (torMap _ G.onH)) := ⟨by rw [G.map_eis]; exact hu.near.1, h𝔰'⟩
  have e : (S.eis O _).map (u.pull (torMap _ G.onH)) ≤ (maximalIdeal R).comap k := by rw [G.map_eis]; exact Ideal.map_le_iff_le_comap.2 hx.1.2.eis_le
  have l := sup_le e <| link_le P hS hu' (fun i => (Ideal.map_mono (IU_le_eis_ideal i)).trans e) (by
    rw [(conj_eq h G rfl hu.near hu').2, ← Ideal.map_le_iff_le_comap, ← sheet_map h hu.near hx.1, hx.2]; exact bot_le)
  rw [← Ideal.map_sup, Ideal.map_le_iff_le_comap] at l
  rw [Pt.map_pull]
  exact (hu'.seed.iff_of_le (Pt.centre_map_le _ k)).2 l

end ArtinAllFields.AdicCompletionLimits
