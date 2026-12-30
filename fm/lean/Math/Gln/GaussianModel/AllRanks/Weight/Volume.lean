import Gln.GaussianModel.AllRanks.Weight.Word
import Gln.GaussianModel.AllRanks.Weight.LatticeColength
import Gln.GaussianModel.AllRanks.Weight.FatPoints.Defs

noncomputable section

namespace Grand

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms FunField Weight Lin.Sub

variable {E E' : Type} [VField E] [VField E'] {G : Maass.HaarGroup} {F : FunField (lin E) G} {A B : F.K.Sub Unit} {c : E} {Y : (lin E).Sub Unit}

namespace FunField.FatPoint

variable {φ : E →ᵥ E'} {z : Laurent.Frame} (Ψ : F.FatPoint φ z) {γ : Type*} [MulAction 𝔖 γ] {x : γ}

theorem mono (a : A ⫫ z) (b : B ⫫ z) (l : A ≤ B) : Ψ.ker A ≤ Ψ.ker B := by
  obtain ⟨e, h⟩ := ran_surjective (Ψ.ker A)
  simpa [h] using Ψ.map_le (c := 1) (by simp) a b (by simpa) h.le

theorem ran_le_ker (h : c ⫫ z) : ran (φ c) ≤ Ψ.ker (F.emb (ran c)) := by
  simpa using Ψ.map_le (B := ⊤) (a := 1) h (by simp) (by apart) (imageBy_top ..).le (by simp [Ψ.map_top])

theorem ker_apart (b : B ⫫ z) (h : B ⫫ x) (k : z ⫫ x) : Ψ.ker B ⫫ x := h.of₂ k fun g p q => by rw [← Ψ.map_smul q b, p]

theorem rk_imageBy (u : IsUnit c) (h : c ⫫ z) (b : B ⫫ z) : rk (Ψ.ker (imageBy F.emb c B)) = rk (Ψ.ker B) := by
  have k {c : E} {B} (u : IsUnit c) (h : c ⫫ z) (b : B ⫫ z) : rk (Ψ.ker B) ≤ rk (Ψ.ker (imageBy F.emb c B)) := by
    obtain ⟨e, k⟩ := ran_surjective (Ψ.ker B)
    simpa [← k, rank_unit_mul (u.map φ)] using rk_mono (Ψ.map_le h b (by apart) le_rfl k.le)
  refine le_antisymm ?_ (k u h b)
  simpa [← imageBy_mul, Ring.inverse_mul_cancel _ u] using k (B := imageBy F.emb c B) u.ringInverse (by apart) (by apart)

theorem exists_vol (Q : Word F) : ∃ r, ∀ M : Letter F, M.word = Q → M ⫫ z → r = colen (Ψ.ker M.B) (φ M.op) / (1 - rk M.B) := by
  obtain ⟨M, rfl, h⟩ := Q.exists_apart z
  refine ⟨colen (Ψ.ker M.B) (φ M.op) / (1 - rk M.B), fun N e k => ?_⟩
  obtain ⟨g, rfl⟩ := Word.word_eq.1 e
  obtain ⟨f, a, b⟩ := h.exists_glue (g := g) (h := 1) (by simpa)
  simp [← a, Ψ.map_smul (b.trans (one_smul ..)) (Letter.B_apart h)]

def vol (Q : Word F) : ℝ := (Ψ.exists_vol Q).choose

theorem vol_word {M : Letter F} (h : M ⫫ z) : Ψ.vol M.word = colen (Ψ.ker M.B) (φ M.op) / (1 - rk M.B) := (Ψ.exists_vol _).choose_spec M rfl h

theorem vol_mul (P Q : Word F) : Ψ.vol (P * Q) = Ψ.vol (P * Q.sys) + Ψ.vol (P.twist * Q) := by
  obtain ⟨N, rfl, _⟩ := Q.exists_apart z
  obtain ⟨M, rfl, h⟩ := P.exists_apart (N, z)
  obtain ⟨h, _⟩ := apart_prod.1 h
  obtain ⟨_, a⟩ := M.within
  obtain ⟨_, b⟩ := N.within
  have e : imageBy F.emb (M.op : E) (M.twist.B ⊔ N.B) = M.B ⊔ N.B := by rw [imageBy_sup, M.imageBy_twist, imageBy_of_apart M.isUnit (by apart)]
  rw [Word.sys_word, Word.twist_word, ← Word.word_mul h, ← Word.word_mul (by apart), ← Word.word_mul (by apart), Ψ.vol_word (by apart),
    Ψ.vol_word (by apart), Ψ.vol_word (by apart)]
  simp only [Letter.mul_B, Letter.mul_op, Letter.sys_B, Letter.sys_op, Letter.twist_op, one_mul, mul_one, 𝒪.coe_mul, map_mul]
  rw [← e, Grand.rk_imageBy _ M.isUnit, ← add_div, colen_mul (φ.within_map.2 a) (φ.within_map.2 b) (Ψ.rk_imageBy M.isUnit (by apart) (by apart))
    fun _ => Ψ.map_le (by apart) (by apart) (by apart) le_rfl]

end FunField.FatPoint

namespace Weight

variable (F) in
structure Seed (w : ℝ) where
  z : Laurent.Frame
  fat : F.FatPoint (.id E) z
  unit : ℝ
  pos : 0 < unit
  width : 0 < w
  corank {B : F.K.Sub Unit} : B ⫫ z → 1 - rk (fat.ker B) = unit * (w - F.var.h0 B w)

variable {w : ℝ}

theorem imageBy_Γ_le {T} (m : T ∈ F.var.frames) (l : Lies T.sitesᶜ c) (o : On T.sitesᶜ B) :
    imageBy F.emb c (F.var.Γ T B) ≤ F.var.Γ T (imageBy F.emb c B) := by
  have g := F.emb.on (Op.lies_iff.1 ((toOp E).lies_iff.2 l))
  refine le_trans (map_mono _ ?_) (F.var.map_Γ_le T _ _)
  rw [F.var.Γ_inf m ⟨F.field _, Class.comap _ o⟩ ⟨F.field _, g⟩, F.var.Γ_comap m ⟨F.field _, o⟩, F.var.Γ_const m (F.const_emb _) g]
  intro x ⟨a, b⟩
  suffices x ∈ (T.K 0).pow _ from ⟨⟨a, this⟩, b, this⟩
  have t : (fun _ => x (.inl ())) ∈ T.K 0 := by simpa using F.var.Γ_le T B a
  refine mem_pow.2 (Sum.rec (fun _ => t) fun _ => imageBy_le_self F.emb l (by simpa using T.on_K 0) ?_)
  exact ⟨x, ⟨by simpa, b⟩, by simp⟩

theorem nonempty_seed (p : 0 < w) : Nonempty (Seed F w) := by
  obtain ⟨T, m, rfl, -⟩ := F.var.exists_frame w Set.countable_empty
  choose X e using fun B : F.K.Sub Unit => F.const_iff.1 (F.var.const_Γ T B)
  have t : F.emb (X ⊤) = T.K 0 := by simp [e, F.var.Γ_const m (Class.top _) (Class.top _)]
  obtain ⟨C, c⟩ := exists_isCompl (X ⊤)
  obtain ⟨S, s, l⟩ := exists_lies C
  obtain ⟨z, u⟩ : ∃ z : Laurent.Frame, S ∪ T.sites ⊆ Set.range z := by
    let a : Laurent.Frame := default
    obtain ⟨_⟩ := Set.countable_infinite_iff_nonempty_denumerable.1 ⟨(s.union T.countable).union (Set.countable_range a),
      (Set.infinite_range_of_injective a.injective).mono Set.subset_union_right⟩
    let f := (Denumerable.eqv ↑(S ∪ T.sites ∪ Set.range a)).symm
    exact ⟨⟨fun n => f n, Subtype.val_injective.comp f.injective⟩, fun x h => ⟨f.symm ⟨x, .inl h⟩, by simp⟩⟩
  obtain ⟨u, u'⟩ := Set.union_subset_iff.1 u
  replace l := l.mono u
  have off {α : Type} [MulAction 𝔖 α] {a : α} (h : a ⫫ z) : Lies T.sitesᶜ a := (apart_frame_iff.1 h).mono (Set.compl_subset_compl.2 u')
  refine ⟨z, ⟨fun B => X B ⊔ C, fun {g B} h _ => ?_, fun {a A B x} i j _ k r => ?_, c.sup_eq_top⟩, T.unit, T.unit_pos, p, fun {B} h => ?_⟩
  · have f : ∀ s ∈ Set.range z, g s = s := Set.forall_mem_range.2 (Frame.smul_eq_iff.1 h)
    have : T.move g = T := Maass.Frame.ext (funext fun D => (FunField.on_iff_lies.1 (On.mono (T.on_K D) u')).fixed f) rfl rfl
      (Set.EqOn.image_eq_self fun s m => f s (u' m))
    rw [← Converse.perm_eq, Hom.map_sup, Converse.perm_eq (X := C), l.fixed f]
    congr 1
    rw [← F.emb.eq_iff, F.emb.map_perm, e, e, ← F.var.Γ_move, this]; rfl
  · refine (imageBy_id_ran a x).ge.trans ((imageBy_mono _ _ r).trans ((imageBy_sup ..).trans_le (sup_le_sup ?_ ?_)))
    · rw [← F.emb.le_iff, map_imageBy, e, e]; exact (imageBy_Γ_le m (off i) (off j)).trans (F.var.Γ_mono T k)
    · exact imageBy_le_self _ (apart_frame_iff.1 i) (by rwa [compl_compl])
  have b : X B ≤ X ⊤ := by rw [← F.emb.le_iff, e, e]; exact F.var.Γ_mono T le_top
  have r := rk_sup_add_inf (X B) C
  have r' := rk_sup_add_inf (X ⊤) C
  rw [(c.disjoint.mono_left b).eq_bot, ← F.emb.rk_eq (X B), e, F.var.rk_Γ m ⟨F.field _, off h⟩] at r
  rw [c.inf_eq_bot, c.sup_eq_top, ← F.emb.rk_eq (X ⊤), t, T.rk_K] at r'
  simp [p.le] at r r'
  linarith

namespace Seed

variable (T : Seed F w)

theorem corank_le (b : F.var.Subbundle₃ B) (h : B ⫫ T.z) : 1 - rk (T.fat.ker B) ≤ T.unit * (w * (1 - rk B) + F.var.ht B) :=
  (T.corank h).trans_le (mul_le_mul_of_nonneg_left (by linarith [F.var.le_ht b w]) T.pos.le)

theorem excess_fat_ker_le (b : F.var.Subbundle₃ B) (h : B ⫫ T.z) (k : Y ⫫ T.z) : exc Y (T.fat.ker B) ≤ T.unit * (w * (1 - rk B) + F.var.ht (B ⊓ F.emb Y)) := by
  obtain ⟨e, ⟨-, -, rfl⟩, o⟩ := exists_int_idem_apart k
  have i : B ⊓ F.emb (ran e) ⫫ T.z := by apart
  refine (excess_mono₃ (T.fat.ran_le_ker o) (T.fat.mono i h inf_le_left)).trans ?_
  rw [excess_of_ge₂ (T.fat.mono i (emb_apart k) inf_le_right), ← sub_sub_sub_cancel_left _ _ 1, T.corank i, T.corank (emb_apart k), ← mul_sub,
    F.var.h0_const (F.const_emb _), max_eq_left T.width.le]
  refine mul_le_mul_of_nonneg_left ?_ T.pos.le
  nlinarith [F.var.le_ht (Class.inf _ b (F.bundle_emb (ran e))) w, rk_sup_add_inf B (F.emb (ran e)), rk_le_one (B ⊔ F.emb (ran e)), T.width]

end Seed

end Weight

end Grand
