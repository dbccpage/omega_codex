import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CrossRatioCovering

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative
open ProPGrothendieck.MeasureValuedCocycles (Pf)
section
variable {p : ℕ} [Fact p.Prime] {r : ℕ} {P : Type} [Group P] [TopologicalSpace P] {S : CuspidalExtension.ProPSurfaceGroup p 0 r P} {O : Subgroup P} {a b c d o x : Cusp₂ S} {κ : CuspidalAut S}
  (H : AllLayersGenusZero S) (l : IsLayer₂ S O) {k : Type} [Field k] {u : Subgroup P → Cusp₂ S → k} {ζ : ℕ → k} (A : At u ζ) (T : TransportsAllCrossRatios u id κ) (h : CuspidalAut.PreservesLayerAndCuspClasses κ O)
def UpN (κ : CuspidalAut S) (O : Subgroup P) (a o : Cusp₂ S) : Prop := ∀ c, ThreeDistinctCuspClasses O a o c → ∀ y ∈ O, κ.1.2.2 c = y • c → ps O a o y = 0
include H l A T h
theorem up_eq (s : ThreeDistinctCuspClasses O a b c) {y} (m : y ∈ O) (i : κ.1.2.2 c = y • c) (z : ps O a b y = 0) : UpN κ O a b := fun d t y' m' j => PadicInt.ext_of_toZModPow.1 fun n => by
  obtain ⟨v, w⟩ := H.mv l A h s t m m' i j n
  rw [T _ a b c d (l.step n s.1) (s.mono (coveringSubgroup_le n)) (t.mono (coveringSubgroup_le n))] at w
  have := (A.prim n).pow_inj (PadicInt.appr_lt _ _) (PadicInt.appr_lt _ _) (mul_right_cancel₀ v w)
  rw [← z]
  exact congrArg Nat.cast this.symm
variable (f : κ.1.2.2 o = o)
include f
theorem up_off (t : ThreeDistinctCuspClasses O a b o) : UpN κ O a b := up_eq H l A T h t O.one_mem (by rw [f, one_smul]) ((H O l).2.1.ps a b).one
theorem up_step (n : ¬ SameCuspClass O x o) (z : UpN κ O x o) : CuspidalAut.PreservesLayerAndCuspClasses κ (sb O x o 1) ∧ ∀ a, ¬ SameCuspClass (sb O x o 1) a o → UpN κ (sb O x o 1) a o := by
  obtain ⟨g, K, pw, -⟩ := H O l
  have l' := l.step 1 n
  have le : sb O x o 1 ≤ O := coveringSubgroup_le 1
  obtain ⟨c, t⟩ := g.third x o
  obtain ⟨y, m, e⟩ := h.2 c
  have h' := H.kp l' A T (H.keepsLayer_sb l h x o 1) (ThreeDistinctCuspClasses.mono le ⟨n, t⟩) (K.fst n 1 (h.2 x)) (K.snd n 1 (h.2 o)) (e ▸ (K.sameCuspClass_smul_iff_pow_dvd ⟨n, t⟩ 1 m).2 (z c ⟨n, t⟩ y m e ▸ dvd_zero _))
  have Z : UpN κ (sb O x o 1) x o := fun c t y m e => (mul_eq_zero.1 ((pw x o 1 n y m).symm.trans (z c ⟨n, mt (K.fst n 1) t.2.1, mt (K.snd n 1) t.2.2⟩ y (le m) e))).resolve_left
    (pow_ne_zero _ PadicInt.prime_p.ne_zero)
  refine ⟨h', fun a i => ?_⟩
  by_cases j : SameCuspClass (sb O x o 1) a x
  · exact fun c t y m e => ps_congr j .rfl ▸ Z c ⟨mt (.mono le) n, mt j.iff.2 t.2.1, t.2.2⟩ y m e
  have t : ThreeDistinctCuspClasses O x o a := ⟨n, mt (K.fst n 1) j, mt (K.snd n 1) i⟩
  have t' := (t.cl ⟨_, K.gm x, rfl⟩).mono le
  have q : ¬ SameCuspClass (sb O x o 1) (gn O x • a) a := by
    rw [K.sameCuspClass_smul_iff_pow_dvd t 1 (K.gm x), (K.ps x o).2.2, dv, if_pos .rfl, if_neg n, sub_zero, pow_one]
    exact PadicInt.prime_p.not_dvd_one
  obtain ⟨y, m, e⟩ := h'.2 (gn O x • a)
  exact up_eq H l' A T h' ⟨i, q, t'.2.2⟩ m e (by
    rw [(H _ l').2.1.add a x o m, Z _ t' y m e, up_off H l' A T h' f ⟨j, mt .symm i, mt .symm t'.1⟩ _ ⟨j, q, t'.2.1⟩ y m e, add_zero])
theorem up_one (z : ∀ a, ¬ SameCuspClass O a o → UpN κ O a o) {y e ψ} (m : y ∈ O) (i : κ.1.2.2 c = y • c) (s : IsCuspCharacter O e ψ) (n : e c ≠ 0) (w : ψ y = 0) (j : ¬ SameCuspClass O a o) : ps O a o y = 0 := by
  obtain ⟨⟨-, B, -, t, -⟩, K, -⟩ := H O l
  have sp : ∀ o', (∀ b, ¬ SameCuspClass O c b → ¬ SameCuspClass O b o' → ps O b o' y = 0) → ps O c o' y = 0 := fun o' v => by
    obtain ⟨b, ⟨q, q'⟩, q''⟩ := t c
    rw [K.span t s o' m, Finset.sum_eq_single_of_mem b q fun b' i n => by
      rw [(em _).elim (K.self · m) (v b' fun f => n (q'' b' ⟨i, f⟩)), mul_zero], ← K.cls s q', ← ps_congr q' .rfl] at w
    exact (mul_eq_zero.1 w).resolve_left n
  by_cases q : SameCuspClass O c o
  · have := K.add a o a m
    rwa [K.self .rfl m, ← ps_congr q (.rfl (a := a)), sp a fun b v v' => up_off H l A T h f ⟨v', mt q.trans v, mt .symm j⟩ c ⟨v', v, fun g => j (g.symm.trans q)⟩ y m i, add_zero, eq_comm] at this
  by_cases q' : SameCuspClass O c a
  · exact ps_congr q' .rfl ▸ sp o fun b v v' => z b v' c ⟨v', v, q⟩ y m i
  exact z a j c ⟨j, q', q⟩ y m i
end
theorem up_of (ly : LayersGenusZero) (tl : LayerTowerIntersection) : InnerOfCrossRatioPreserving := by
  intro p _ n P _ _ _ S k _ u ζ κ A x1 h T
  have H : AllLayersGenusZero S := ly p n P S
  obtain ⟨g, K, -⟩ := H ⊤ .top
  obtain ⟨-, -, o, -⟩ := id g
  obtain ⟨x, nx, -⟩ := g.third o o
  obtain ⟨c, t⟩ := g.third x o
  obtain ⟨y, -, e⟩ := h.2 o
  obtain ⟨y', -, e'⟩ := h.2 c
  obtain ⟨j, -, -, cs⟩ := K.cusp o
  obtain ⟨q, hq⟩ : ∃ q, q = o.1 (p ^ j * ps ⊤ x o (y⁻¹ * y')) * y⁻¹ := ⟨_, rfl⟩
  have T' : TransportsAllCrossRatios u id (inn S q * κ) := H.coordinate_transport_mul (A.inn _ q rfl) T
  have h' : CuspidalAut.PreservesLayerAndCuspClasses (inn S q * κ) ⊤ := ⟨CuspidalAut.mp_top, fun a => SameCuspClass.trans ⟨q, trivial, rfl⟩ (h.2 a)⟩
  have f : (inn S q * κ).1.2.2 o = o := show q • κ.1.2.2 o = o by rw [e, hq, mul_smul, inv_smul_smul, cusp_smul_self]
  have z := up_eq H .top A T' h' ⟨nx, t⟩ (y := q * y') trivial (show q • κ.1.2.2 c = _ by rw [e', mul_smul]) (by
    rw [hq, mul_assoc, (K.ps x o).2.1 _ trivial _ trivial, cs _ _ _ (K.ps x o), dv, if_neg (mt .symm nx), if_pos .rfl]; ring)
  have x2 : (inn S q * κ).1.2.1 = 1 := (one_mul _).trans x1
  suffices ∀ s, (inn S q * κ).1.1 s = s from ⟨q⁻¹, by rw [map_inv]; exact eq_inv_of_mul_eq_one_right (MulEquiv.ext this)⟩
  generalize inn S q * κ = α at *
  obtain ⟨h₀, z₀⟩ := up_step H .top A T' h' f nx z
  have l₀ := IsLayer₂.top.step 1 nx
  generalize sb ⊤ x o 1 = O at h₀ z₀ l₀
  obtain ⟨g₀, K₀, -⟩ := H O l₀
  have fx : ∀ c, α.1.2.2 c = c := fun c => by
    obtain ⟨b, nb, -⟩ := g₀.third c c
    obtain ⟨v, m, w⟩ := h₀.2 c
    obtain ⟨i, -, cm, cv⟩ := K₀.cusp c
    have s := K₀.ps b c
    have cv : ∀ t, ps O b c (c.1 (p ^ i * t)) = -t := fun t => by rw [cv _ _ _ s, dv, if_neg (mt .symm nb), if_pos .rfl]; ring
    have m' := (cm _).2 (dvd_mul_right _ (ps O b c v))
    have w' : α.1.2.2 c = (v * c.1 (p ^ i * ps O b c v)) • c := by rw [mul_smul, cusp_smul_self, w]
    have s' := s.2.1 _ m _ m'
    rw [cv, add_neg_cancel] at s'
    replace m' := mul_mem m m'
    generalize v * c.1 (p ^ i * ps O b c v) = y at w' s' m'
    rw [w', tl p n P S y o {N | IsLayer₂ S N ∧ N ≤ O ∧ y ∈ N ∧ CuspidalAut.PreservesLayerAndCuspClasses α N ∧ ∀ a, ¬ SameCuspClass N a o → UpN α N a o} ⟨O, l₀, le_rfl, m', h₀, z₀⟩ fun N ⟨l, le, m, h, z⟩ =>
      ⟨m, l, fun a n => ⟨l.step 1 n, (coveringSubgroup_le 1).trans le, ((H N l).2.1.mem _ _ _ _).2 ⟨m, up_one H l A T' h f z m w' (s.res le) ?_ s' n ▸ dvd_zero _⟩, up_step H l A T' h f n (z a n)⟩⟩, one_smul]
    obtain ⟨i', g', -⟩ := (H N l).2.1.cusp c
    obtain ⟨t, ht⟩ := (cm _).1 (g' ▸ le ((H N l).2.1.gm c))
    show ps O b c _ ≠ 0
    rw [g', ht, cv, neg_ne_zero]
    exact right_ne_zero_of_mul (ht ▸ pow_ne_zero _ PadicInt.prime_p.ne_zero)
  intro s
  by_contra ne
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := (α.1.1 s)⁻¹ * s)) fun e => ne (inv_mul_eq_one.1 e.symm)
  obtain ⟨_, i⟩ := S.pro U.toOpenSubgroup
  have lc : IsLocallyConstant (QuotientGroup.mk' U.toSubgroup) := (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk
  have := (S.univ (P ⧸ U.toSubgroup) (.of_card i) 1 1 (fun i => QuotientGroup.mk' _ (S.c i (ofAdd 1))) (by
    simpa [CuspidalExtension.rel, map_list_prod, List.map_ofFn, Function.comp_def, -List.ofFn_succ, -QuotientGroup.mk'_apply] using congrArg (QuotientGroup.mk' U.toSubgroup) S.one)).unique (y₁ := (QuotientGroup.mk' _).comp α.1.1.toMonoidHom)
    ⟨lc.comp_continuous α.2.1, (·.elim0), (·.elim0), fun i => congrArg (QuotientGroup.mk' _) (by
      have := α.2.2.2 (⟨fun t => S.c i (ofAdd t), i, 1, by simp⟩ : Cusp₂ S) 1
      exact this.trans ((congrFun (congrArg Subtype.val (fx _)) _).trans (by simp [x2])))⟩ ⟨lc, (·.elim0), (·.elim0), fun _ => rfl⟩
  exact hU (QuotientGroup.eq.1 (DFunLike.congr_fun this s)) rfl
end ProPGrothendieck.AbsoluteGenusZero
