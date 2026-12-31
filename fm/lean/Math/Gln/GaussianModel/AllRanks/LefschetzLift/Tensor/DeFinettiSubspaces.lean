import Gln.GaussianModel.Ramanujan.Field.DeFinetti.InnerSymmetries

noncomputable section
namespace Grand.Lift
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv SteinbergRankThree.Bundles SteinbergRankThree.Bundles.DeFinettiTheory RamanujanBound RamanujanBound.DeFinettiTheory
open GaussianFoundations.Laurent (Op OpField OpHom)

variable {M N : Lin}

theorem mem_img {x : Op N} {A : N.Sub Unit} {v} : v ∈ img x A ↔ ∃ a, (fun _ => a) ∈ A ∧ x a = v () := by
  simp [img, Laurent.exists_unit_fun, Laurent.unit_fun_eq]

theorem img_eq (x : Op N) (A) : img x A = (x.graph ⊓ A.comap .fst).map .snd := by
  ext v
  simp only [mem_img, mem_map, mem_inf, mem_graph, mem_comap]
  exact ⟨fun ⟨a, m, e⟩ => ⟨Sum.elim (fun _ => a) v, ⟨e, by simpa⟩, by simp⟩, fun ⟨z, ⟨e, m⟩, k⟩ => ⟨z (.inl ()), by simpa using m, by simp [e, ← k]⟩⟩

def pre (x : Op N) (B : N.Sub Unit) : N.Sub Unit := (x.graph ⊓ B.comap .snd).map .fst

@[simp] theorem mem_pre {x : Op N} {B : N.Sub Unit} {v} : v ∈ pre x B ↔ (fun _ => x (v ())) ∈ B := by
  simp only [pre, mem_map, mem_inf, mem_graph, mem_comap]
  exact ⟨fun ⟨z, ⟨e, m⟩, k⟩ => by simpa [← k, e] using m, fun m => ⟨Sum.elim v fun _ => x (v ()), ⟨rfl, by simpa⟩, by simp⟩⟩

theorem map_img (φ : Hom M N) (x : Op M) (A) : φ (img x A) = img (x.map φ) (φ A) := by simp [img_eq]

theorem map_pre (φ : Hom M N) (x : Op M) (A) : φ (pre x A) = pre (x.map φ) (φ A) := by simp [pre]

def Square (x : Op N) (A B C D : N.Sub Unit) : Prop := A ⊓ pre x B = C ∧ img x A ⊔ B = D

theorem keeps_square [Sited M] [Ranked N] {Y : System M} {φ : Lax M N} (k : Y.exact.Keeps φ) (r : Y.ring) {A B C D : M.Sub Unit}
    (a : Y.exact A) (b : Y.exact B) (c : Y.exact C) (d : Y.exact D) (h : Square r.1 A B C D) : img (k.hom r) (φ A) ⊔ φ B = φ D := by
  refine le_antisymm (sup_le (k.image_le r a (le_sup_left.trans h.2.le)) (φ.mono (le_sup_right.trans h.2.le))) ?_
  obtain ⟨X, x, mx⟩ := Y.exact_graph (Y.exact.prod a b) r (.inl ())
  obtain ⟨X₁, x₁, m₁⟩ := Y.exact_graph c r ()
  obtain ⟨X₂, x₂, m₂⟩ := Y.exact_graph x₁ r (.inl ())
  let f : Mat ((Unit ⊕ Unit) ⊕ Unit) Unit := .snd - .pull fun _ => .inl (.inr ())
  have e₁ : X ⊓ ker f = X₂ := by
    ext z
    simp only [mem_inf, mx, m₂, m₁, ← h.1, mem_pre, mem_prod, f]
    simp [Laurent.unit_fun_eq, sub_eq_zero]
    exact ⟨fun ⟨⟨⟨p, q⟩, u⟩, v⟩ => ⟨⟨⟨p, u ▸ v ▸ q⟩, u.trans v⟩, u⟩, fun ⟨⟨⟨p, q⟩, u⟩, v⟩ => ⟨⟨⟨p, by rwa [u] at q⟩, v⟩, v.symm.trans u⟩⟩
  have e₂ : X.map f = D := by
    ext v
    simp only [← h.2, mem_map, mx, mem_prod, Lin.Sub.mem_sup, mem_img]
    refine ⟨fun ⟨z, ⟨⟨p, q⟩, u⟩, e⟩ => ⟨fun _ => z (.inr ()), ⟨_, p, u⟩, _, neg_mem q, ?_⟩,
      fun ⟨w, ⟨y, p, u⟩, w', q, e⟩ => ⟨Sum.elim (Sum.elim (fun _ => y) (-w')) w, ⟨⟨p, neg_mem q⟩, u⟩, ?_⟩⟩ <;> ext <;> simp [← e, f, sub_eq_add_neg]
  rw [← e₂, k.map x (e₁ ▸ x₂) (e₂ ▸ d), map_le_iff]
  intro z m
  have p := φ.le_comap (f := .pull fun _ : Unit => .inl (.inl ())) (Y := A) (fun z m => by simpa using (mem_prod.1 ((mx z).1 m).1).1) m
  have q := φ.le_comap (f := .pull fun _ : Unit => .inl (.inr ())) (Y := B) (fun z m => by simpa using (mem_prod.1 ((mx z).1 m).1).2) m
  have u := φ.le_comap (f := .pull (Sum.map .inl id)) (Y := r.1.graph) (fun z m => by simpa [mem_graph] using ((mx z).1 m).2) m
  rw [← k.graph_op, mem_comap, mem_graph] at u
  have : f.app z = (fun _ => z (.inr ())) - fun _ => z (.inl (.inr ())) := by ext; simp [f]
  rw [mem_comap, this]
  exact sub_mem (le_sup_left (b := φ B) (mem_img.2 ⟨z (.inl (.inl ())), by simpa using p, by simpa using u⟩))
    (le_sup_right (a := img _ _) (by simpa using q))

section
variable {L : Lin} [Tensor L] [Complete L] [Laurent.Products L] {x y z : Op L}

theorem dvd_of_range_le (h : y.range ≤ x.range) : x ∣ y := by
  obtain ⟨u, e⟩ := Op.regular x
  refine ⟨u * y, Op.ext fun a => ?_⟩
  obtain ⟨b, k⟩ := Op.mem_range.1 (@h (fun _ => y a) (by simp))
  simpa [← k] using congr($e b).symm

theorem eq_add_of_range_le (h : z.range ≤ x.range ⊔ y.range) : ∃ u v, z = x * u + y * v := by
  obtain ⟨w, e⟩ := Op.regular x
  obtain ⟨v, k⟩ : (1 - x * w) * y ∣ (1 - x * w) * z := dvd_of_range_le <| by
    have := img_mono (x := 1 - x * w) h
    rw [img_sup, ← img_top, ← img_top, ← img_top, img_img, img_img, img_img, sub_mul _ _ x, e] at this
    simpa using this
  exact ⟨w * (z - y * v), v, by linear_combination (norm := noncomm_ring) k⟩

end

variable [Ranked N] {𝔄 α R : Type} [Ring 𝔄] [MulAction (Perm Site) 𝔄] [MulAction (Perm Site) α] [OpField R]

theorem exists_keep (Y : Symmetric N) (f : 𝔄 →+* Op N) (Z : α → N.Sub Unit) (c : R →+* 𝔄) (s : ∀ (g : Perm Site) a, c (g • a) = g • c a)
    (m : ∀ x, ∃ S : Set Site, S.Countable ∧ (fun g : Perm Site => f (g • x)) ∈ Y.gen S)
    (t : ∀ a, ∃ S : Set Site, S.Countable ∧ (fun g : Perm Site => Z (g • a)) ∈ Y.test S) :
    ∃ (K : Type) (_ : OpField K) (T : 𝔄 →+* K) (e : α → K), (∀ (g : Perm Site) x, T (g • x) = g • T x) ∧
      (∀ (g : Perm Site) a, e (g • a) ∣ g • e a) ∧ (∀ a, ‖e a‖ = rk (Z a)) ∧
      ∀ x a b c d, Square (f x) (Z a) (Z b) (Z c) (Z d) → e d ∣ T x * e a ∧ e d ∣ e b ∧ ∃ u v, e d = T x * e a * u + e b * v := by
  obtain ⟨M, _, i, e⟩ := Y.isOrbits.exists_sited
  replace e : Y.Onto i := @e
  choose a q using fun x => (m x).elim fun _ o => e.gen o.1 o.2
  choose P ex p using fun x => (t x).elim fun _ o => e.test o.1 o.2
  have r (x) : Op.mapHom i.toHom (a x).1 = f x := by simpa using q x 1
  have p₁ (x) : i (P x) = Z x := by simpa using p x 1
  have inj := op_map_injective i
  let a' : 𝔄 →+* (Y.system i).ring := .mk' ⟨⟨a, Subtype.ext (inj (by simp [-Op.mapHom_apply, r]))⟩,
    fun _ _ => Subtype.ext (inj (by simp [-Op.mapHom_apply, r]))⟩ fun _ _ => Subtype.ext (inj (by simp [-Op.mapHom_apply, r]))
  obtain ⟨F, _, _, φ, h, k, -⟩ := (Y.system i).exact.exists_field isClosed_univ trivial (by simp)
  obtain ⟨E, swaps, op, sub⟩ := exists_swaps k h e.inner
  obtain ⟨A, hA⟩ : ∃ A : 𝔄 →+* Op F, ∀ x, A x = k.hom (a x) := ⟨k.hom.comp a', fun _ => rfl⟩
  have sm (g : Perm Site) (x) : A (g • x) = g • A x :=
    Op.graph_inj.1 (by simp [-Op.graph_inj, hA, k.graph_op, map_injective i ((r _).trans (q x g).symm), h])
  obtain ⟨σ, t⟩ := exists_fEmb_of_dense (a := (Laurent.toOp R).toRingHom) (b := A.comp c) Laurent.toOp_surjective.denseRange
    (fun x => by rw [norm_action, norm_action]) fun g x => ⟨g • x, by simp, by simp [s, sm]⟩
  have rich : E.Rich := ⟨fun ι _ _ => by
    obtain ⟨Φ, p, -⟩ := (Laurent.Products.out (L := Laurent.lin R)).packings ι
    refine ⟨_, p.hom σ.toHom, Laurent.mem_of_graphs (P := E.toClass.preimage σ.toHom) (Laurent.toOp_surjective.forall.2 fun a => ?_) Φ⟩
    exact Class.preimage_apply.2 ((t a).symm ▸ (hA (c a)).symm ▸ op _ :), swaps⟩
  obtain ⟨L, _, _, _, ⟨τ⟩⟩ := Laurent.exists_products (SubField.Rich.of_image (F := ⊤) E.incl (by rwa [← SitedFieldEmbedding.range, E.range_incl]))
  obtain ⟨B, b⟩ := exists_action_lift E.incl.toEmb A fun x => E.exists_incl (hA x ▸ op _)
  choose Q hQ using fun x => E.exists_incl (sub _ (ex x))
  choose w _ hw _ using fun x => Op.exists_proj (exists_isCompl (τ (Q x))).choose_spec
  have mv {L L' : Lin} [Sited L] [Sited L'] (σ : SitedFieldEmbedding L L') (g : Perm Site) (x) : g • Op.mapHom σ.toHom x = Op.mapHom σ.toHom (g • x) :=
    Op.graph_inj.1 (by simp)
  refine ⟨Op L, inferInstance, (Op.mapHom τ.toHom).comp B, w, fun g x => ?_, fun g x => dvd_of_range_le ?_, fun x => ?_, fun x u v y z sq => ?_⟩
  · rw [RingHom.comp_apply, RingHom.comp_apply, mv]
    exact congrArg _ (op_map_injective E.incl.toEmb (by rw [b, sm, ← b]; exact mv ..))
  · have : perm g (Q x) = Q (g • x) := E.incl.eq_iff.1 (by simp [hQ, ← h, i.eq_iff.1 ((p x g).trans (p₁ _).symm)])
    simp [hw, ← this]
  · rw [← Op.rk_range, hw, τ.rk_eq, ← E.incl.rk_eq, hQ, k.rk_eq (ex x), ← p₁, i.rk_eq]
  have := keeps_square k (a x) (ex u) (ex v) (ex y) (ex z) <| by
    simp only [← r, ← p₁, Square, Op.mapHom_apply] at sq
    exact ⟨i.eq_iff.1 (by simpa [map_pre] using sq.1), i.eq_iff.1 (by simpa [map_img] using sq.2)⟩
  have : img (B x) (Q u) ⊔ Q v = Q z := E.incl.eq_iff.1 <| by
    rw [← hA, ← b] at this
    simpa [map_img, hQ] using this
  have : ((Op.mapHom τ.toHom).comp B x * w u).range ⊔ (w v).range = (w z).range := by
    rw [← img_top, ← img_img, img_top, hw, hw, hw, ← this]; simp [map_img]
  exact ⟨dvd_of_range_le (this ▸ le_sup_left), dvd_of_range_le (this ▸ le_sup_right), eq_add_of_range_le this.ge⟩

end Grand.Lift
