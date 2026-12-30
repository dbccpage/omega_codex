import Gln.GaussianModel.AllRanks.Weight.Defs
import Gln.GaussianModel.MaassForms.RichFields.Point
import Gln.GaussianModel.QuaternionForms.Rings.IndependentCopies

noncomputable section

namespace Grand

open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois QuaternionForms Lin.Sub

section
variable {E E' : Type} [OpField E] [OpField E'] {K K' : Lin} [Tensor K] [Tensor K'] (j : SitedFieldEmbedding (lin E) K) {a c d : E} {A B : K.Sub Unit} {S : Set Site}

def opOver : E →+* Op K := (Op.mapHom j.toHom).comp (toOp E).toRingHom

theorem graph_opOver (c : E) : (opOver j c).graph = j (toOp E c).graph := Op.graph_map ..

theorem mem_imageBy {x} : x ∈ imageBy j c B ↔ ∃ y ∈ B, opOver j c (y ()) = x () := by simp [imageBy, ← graph_opOver]

theorem imageBy_le_iff : imageBy j c A ≤ B ↔ ∀ y ∈ A, (fun i => opOver j c (y i)) ∈ B :=
  ⟨fun h y m => h ((mem_imageBy j).2 ⟨y, m, rfl⟩), fun h x m => by obtain ⟨y, m, e⟩ := (mem_imageBy j).1 m; simpa [e] using h y m⟩

@[gcongr] theorem imageBy_mono (c : E) (h : A ≤ B) : imageBy j c A ≤ imageBy j c B := relImage_mono le_rfl h

@[simp] theorem imageBy_one : imageBy j 1 B = B := by ext; simp [mem_imageBy, ← unit_fun_eq]

@[simp] theorem imageBy_zero : imageBy j 0 B = ⊥ := le_bot_iff.1 ((imageBy_le_iff j).2 (by simp [funext_iff]))

@[simp] theorem imageBy_bot : imageBy j c ⊥ = ⊥ := le_bot_iff.1 ((imageBy_le_iff j).2 (by simp +contextual [funext_iff]))

theorem imageBy_mul (c d : E) (B) : imageBy j (c * d) B = imageBy j c (imageBy j d B) := by
  simp only [imageBy, ← graph_opOver]; simp [Op.graph_mul]

theorem imageBy_add_le (h : imageBy j c A ≤ B) (k : imageBy j d A ≤ B) : imageBy j (c + d) A ≤ B := by
  rw [imageBy_le_iff] at *
  exact fun y m => by rw [map_add]; exact add_mem (s := B) (h y m) (k y m)

theorem imageBy_sup (c : E) (A B) : imageBy j c (A ⊔ B) = imageBy j c A ⊔ imageBy j c B := by
  refine le_antisymm ((imageBy_le_iff j).2 fun y m => ?_) (sup_le (imageBy_mono j c le_sup_left) (imageBy_mono j c le_sup_right))
  obtain ⟨a, p, b, q, rfl⟩ := mem_sup.1 m
  exact mem_sup.2 ⟨_, (imageBy_le_iff j).1 le_rfl a p, _, (imageBy_le_iff j).1 le_rfl b q, by ext; simp⟩

theorem rk_imageBy_le (c : E) (B) : rk (imageBy j c B) ≤ rk B := by
  have : exc (imageBy j c B) (imageBy j c ⊥) ≤ _ := exc_relImage_le₂ ..
  simpa using this

theorem rk_imageBy (u : IsUnit c) (B) : rk (imageBy j c B) = rk B := by
  obtain ⟨c, rfl⟩ := u
  exact (rk_imageBy_le ..).antisymm (by simpa [← imageBy_mul] using rk_imageBy_le j ↑c⁻¹ (imageBy j c B))

theorem imageBy_inf (u : IsUnit c) (A B) : imageBy j c (A ⊓ B) = imageBy j c A ⊓ imageBy j c B := by
  refine eq_of_le_of_rk_le (le_inf (imageBy_mono j c inf_le_left) (imageBy_mono j c inf_le_right)) ?_
  have := rk_sup_add_inf (imageBy j c A) (imageBy j c B)
  simp only [← imageBy_sup, rk_imageBy j u] at this ⊢
  linarith [rk_sup_add_inf A B]

@[simp] theorem perm_imageBy (g : 𝔖) : perm g (imageBy j c B) = imageBy j (g • c) (perm g B) := by simp [imageBy]

theorem map_imageBy (σ : SitedFieldEmbedding K K') : σ (imageBy j c B) = imageBy (σ.comp j) c (σ B) := by simp [imageBy]

theorem imageBy_id_ran (c a : E) : imageBy (.id _) c (ran a) = ran (c * a) := by
  ext x
  simp only [imageBy, SitedFieldEmbedding.id_apply, mem_relImage, Op.rel_graph, mem_ran]
  exact ⟨fun ⟨y, ⟨b, h⟩, e⟩ => ⟨b, by rw [mul_assoc, ← h]; exact e.symm⟩, fun ⟨b, h⟩ => ⟨fun _ => a * b, ⟨b, rfl⟩, (h.trans (mul_assoc ..)).symm⟩⟩

@[simp] theorem imageBy_emb (c a : E) : imageBy j c (j (ran a)) = j (ran (c * a)) := by rw [← imageBy_id_ran, map_imageBy]; rfl

theorem imageBy_top (c : E) : imageBy j c ⊤ = j (ran c) := by simpa using imageBy_emb j c 1

@[simp] theorem imageBy_linEmb (φ : E →ₒ E') (c : E) (a : E') : imageBy (linEmb φ) c (ran a) = ran (φ c * a) := by
  rw [← imageBy_id_ran]; simp [imageBy]

theorem imageBy_le_self (l : Lies S c) (o : On Sᶜ B) : imageBy j c B ≤ B := (imageBy_le_iff j).2 fun _ =>
  Op.apply_mem (Indep.symm ⟨S, graph_opOver j c ▸ j.on (Op.lies_iff.1 ((toOp E).lies_iff.2 l)), o⟩)

theorem imageBy_eq_self (u : IsUnit c) (l : Lies S c) (o : On Sᶜ B) : imageBy j c B = B :=
  eq_of_le_of_rk_le (imageBy_le_self j l o) (rk_imageBy j u B).ge

theorem imageBy_of_le (i : c * c = c) (l : B ≤ j (ran c)) : imageBy j c B = B := by
  have k y (m : y ∈ B) : opOver j c (y ()) = y () := by
    obtain ⟨x, -, e⟩ := (mem_imageBy j).1 ((imageBy_top j c).ge (l m))
    rw [← e, ← Op.mul_apply, ← map_mul, i]
  ext x
  exact (mem_imageBy j).trans ⟨fun ⟨y, m, e⟩ => unit_fun_eq.2 ((k y m).symm.trans e) ▸ m, fun m => ⟨x, m, k x m⟩⟩

end

namespace FunField

variable {E E' : Type} [VField E] [VField E'] {G : Maass.HaarGroup} {F : FunField (lin E) G} {c : E} {A B : F.K.Sub Unit} {X : (lin E).Sub Unit}
  {γ : Type*} [MulAction 𝔖 γ] {z : γ} {g : 𝔖}

@[simp] theorem smul_sup : g • (A ⊔ B) = g • A ⊔ g • B := (perm g).map_sup ..
@[simp] theorem smul_inf : g • (A ⊓ B) = g • A ⊓ g • B := (perm g).map_inf ..
@[simp] theorem smul_top : g • (⊤ : F.K.Sub Unit) = ⊤ := (perm g).map_top
@[simp] theorem smul_bot : g • (⊥ : F.K.Sub Unit) = ⊥ := (perm g).map_bot
@[simp] theorem smul_emb : g • F.emb X = F.emb (g • X) := (F.emb.map_perm g X).symm
@[simp] theorem smul_imageBy : g • imageBy F.emb c B = imageBy F.emb (g • c) (g • B) := perm_imageBy ..
@[simp] theorem rk_smul : rk (g • B) = rk B := (perm g).rk_eq B
@[simp] theorem bundle_smul_iff : F.var.Subbundle₃ (g • B) ↔ F.var.Subbundle₃ B := F.var.subbundle_perm g
@[simp] theorem ht_smul : F.var.ht (g • B) = F.var.ht B := F.var.ht_perm g B
@[simp] theorem smul_eq_top : g • B = ⊤ ↔ B = ⊤ := by rw [smul_eq_iff_eq_inv_smul, smul_top]

theorem sup_apart (h : A ⫫ z) (k : B ⫫ z) : A ⊔ B ⫫ z := h.of₂ k (by simp +contextual)
theorem inf_apart (h : A ⫫ z) (k : B ⫫ z) : A ⊓ B ⫫ z := h.of₂ k (by simp +contextual)
theorem emb_apart (h : X ⫫ z) : F.emb X ⫫ z := h.of (by simp +contextual)
theorem imageBy_apart (h : c ⫫ z) (k : B ⫫ z) : imageBy F.emb c B ⫫ z := h.of₂ k (by simp +contextual)
@[simp] theorem top_apart [Nominal γ] : (⊤ : F.K.Sub Unit) ⫫ z := .of_fixed (by simp)
@[simp] theorem bot_apart [Nominal γ] : (⊥ : F.K.Sub Unit) ⫫ z := .of_fixed (by simp)

macro_rules | `(tactic| apart_step) => `(tactic| with_reducible first
  | exact top_apart | exact bot_apart | apply sup_apart | apply inf_apart | apply emb_apart | apply imageBy_apart)

theorem apart_iff_indep : A ⫫ B ↔ Indep A B := Iff.rfl

theorem on_iff_lies {S} : On S B ↔ Lies S B := Iff.rfl

theorem imageBy_le_of_apart : c ⫫ B → imageBy F.emb c B ≤ B := fun ⟨_, l, o⟩ => imageBy_le_self _ l o

theorem imageBy_of_apart (u : IsUnit c) : c ⫫ B → imageBy F.emb c B = B := fun ⟨_, l, o⟩ => imageBy_eq_self _ u l o

theorem bdl_imageBy_emb (b : F.var.Subbundle₃ B) (c : E) : F.var.Subbundle₃ (imageBy F.emb c B) := Class.relImage _ (F.bundle_emb _) b

theorem ht_imageBy_le (b : F.var.Subbundle₃ B) (c : E) : F.var.ht (imageBy F.emb c B) ≤ F.var.ht B := by
  have p : F.var.Subbundle₃ (B.comap (.fst (κ := Unit))) := Class.comap _ b
  have q := F.bundle_emb (toOp E c).graph
  have i := Class.inf _ p q
  unfold imageBy relImage
  linarith [F.var.ht_exact i .snd, F.var.ht_sup_inf p q, F.var.ht_comap_le b (.fst (κ := Unit)), F.ht_emb (toOp E c).graph,
    F.var.ht_nonneg (Class.sup _ p q), F.var.ht_nonneg (Class.inf _ i (Class.comap _ (f := .snd) (Class.bot _)))]

theorem ht_imageBy (b : F.var.Subbundle₃ B) (u : IsUnit c) : F.var.ht (imageBy F.emb c B) = F.var.ht B := by
  obtain ⟨c, rfl⟩ := u
  exact (ht_imageBy_le b _).antisymm (by simpa [← imageBy_mul] using ht_imageBy_le (bdl_imageBy_emb b c) ↑c⁻¹)

theorem VPoint.ran_mul_le (x : F.VPoint E') (h : imageBy F.emb c A ≤ B) {a : E'} (l : ran a ≤ x.pt A) : ran (x.hom c * a) ≤ x.pt B := by
  refine le_trans ?_ ((x.pt.relImage_le (by simp [← graph_opOver]) (by simp [x.pt_emb])).trans (x.pt.mono h))
  rw [x.pt_emb]
  exact (imageBy_linEmb x.hom.toOpHom c a).ge.trans (imageBy_mono _ c l)

@[simp] theorem VPoint.pt_smul (x : F.VPoint E') : x.pt (g • B) = g • x.pt B := x.pt.map_perm g B

theorem VPoint.pt_apart (x : F.VPoint E') (h : B ⫫ z) : x.pt B ⫫ z := h.of fun g e => by rw [← x.pt_smul, e]

macro_rules | `(tactic| apart_step) => `(tactic| with_reducible apply VPoint.pt_apart)

end FunField

end Grand
