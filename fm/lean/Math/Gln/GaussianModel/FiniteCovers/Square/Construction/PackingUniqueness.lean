import Gln.GaussianModel.Foundations.Moduli.Germ.Convergence.Packing
import Gln.GaussianModel.Foundations.Motives.Reductions.Automorphisms

noncomputable section
namespace FiniteCoverTheory.Square.Build
open GaussianFoundations GaussianFoundations.Motives Lin.Sub

variable {L : Lin} [World L] {ι : Type} [Finite ι] {A B : L.Sub (ι ⊕ Unit)} {Q : L.Sub Unit} {C : Class L} {S R : Set Site}

theorem exists_map (a : Packs A Q) (b : Packs B Q) (ca : C A) (cb : C B) :
    ∃ m : L.Map Unit Unit, C m.graph ∧ ∀ {x y}, A.Rel x y → B.Rel x (m y) := by
  choose x hx using a.target
  choose m hm using fun y => (b.source _).2 ((a.source _).1 ⟨y, hx y⟩)
  have key {x' y} (h : A.Rel x' y) : B.Rel x' (m y) := (a.eq_iff (hx y) h).2 rfl ▸ hm y
  have swap x y : (A.comap (.pull Sum.swap)).Rel y x ↔ A.Rel x y := by
    simp only [Lin.Sub.Rel, mem_comap, Mat.pull_app]; congr! 1; ext (_ | _) <;> rfl
  have rel y z : (B.relComp (A.comap (.pull Sum.swap))).Rel y z ↔ m y = z := by
    simp only [rel_relComp, swap]
    exact ⟨fun ⟨_, h, k⟩ => (b.eq_iff (key h) k).1 rfl, fun e => ⟨_, hx y, e ▸ hm y⟩⟩
  let f : L.Map Unit Unit := ⟨m, _, rel⟩
  have e : f.graph = B.relComp (A.comap (.pull Sum.swap)) := by
    ext v; rw [Lin.Map.mem_graph]
    exact (rel _ _).symm.trans (by rw [Lin.Sub.Rel]; congr! 1; ext (_ | _) <;> rfl)
  exact ⟨f, by rw [e]; exact C.relComp cb (C.comap ca), key⟩

theorem exists_aut_of_packs (n : C ≤ Neutral) (a : Packs A Q) (b : Packs B Q) (ca : C A) (cb : C B) :
    ∃ τ : Aut L, C (Aut.graph τ) ∧ ∀ X, τ • pack A X = pack B X := by
  obtain ⟨f, cf, hf⟩ := exists_map a b ca cb
  obtain ⟨g, cg, hg⟩ := exists_map b a cb ca
  have fg y : f (g y) = y := (b.target y).elim fun _ h => (b.eq_iff (hf (hg h)) h).1 rfl
  have gf y : g (f y) = y := (a.target y).elim fun _ h => (a.eq_iff (hg (hf h)) h).1 rfl
  refine ⟨⟨⟨f, g, DFunLike.ext _ _ fg, DFunLike.ext _ _ gf⟩, n cf, n cg⟩, cf, fun X => ?_⟩
  ext y
  simp only [Aut.smul_def, Lin.Map.mem_image, mem_pack]
  exact ⟨fun ⟨_, ⟨x, m, h⟩, e⟩ => ⟨x, m, e ▸ hf h⟩, fun ⟨x, m, h⟩ => ⟨_, ⟨x, m, hg h⟩, fg y⟩⟩

theorem exists_square (a : IsPacking A) (b : IsPacking B) (i : Indep A B) (ca : C A) (cb : C B) :
    ∃ Ψ : L.Sub (ι × ι ⊕ Unit), Packs Ψ (packBase A ⊓ packBase B) ∧ C Ψ ∧ ∀ X, Indep X B → pack Ψ (X.left ι) = pack A X := by
  obtain ⟨Ψ, p, c, e⟩ := Moduli.Germ.exists_product a b i
  refine ⟨Ψ, ?_, c C ca cb, fun X j => by rw [e, b.pack_left j]⟩
  have top : pack Ψ ((packBase A ⊓ packBase B).pow _) = ⊤ := by
    have j : Indep ((packBase A).pow ι) B := by have := i.symm.base.symm; indep
    have h := a.packs.pack_inf_base ⊤
    have k := b.packs.pack_inf_base ⊤
    rw [top_inf_eq] at h k
    rw [e, show (packBase A ⊓ packBase B).pow (ι × ι) = ((packBase A).pow ι).tens ((packBase B).pow ι) by
        ext; simp only [mem_pow, mem_tens, mem_inf, Prod.forall, forall_and]; exact and_congr_left' forall_comm,
      b.pack_tens j, k, b.packs.pack_top, show (⊤ : L.Sub Unit).pow ι = ⊤ by ext; simp, inf_top_eq, h, a.packs.pack_top]
  replace top := congrArg (unpack Ψ) top
  rw [p.packs.unpack_pack, p.packs.unpack_top, inf_eq_right] at top
  obtain ⟨k⟩ := p.nonempty
  have le : packBase Ψ ≤ packBase A ⊓ packBase B := by
    intro x m
    exact mem_pow.1 (top (show (fun _ => x ()) ∈ (packBase Ψ).pow (ι × ι) from mem_pow.2 fun _ => m)) k
  refine eq_of_le_of_rk_le le ?_ ▸ p.packs
  rw [i.symm.base.symm.base.rk_inf, a.rk_base, b.rk_base, p.rk_base]; simp

theorem exists_aut_of_indep (n : C ≤ Neutral) (a : IsPacking A) (b : IsPacking B) (i : Indep A B) (ca : C A) (cb : C B) :
    ∃ τ : Aut L, C (Aut.graph τ) ∧ ∀ X, Indep X A → Indep X B → τ • pack A X = pack B X := by
  obtain ⟨Ψ, p, c, e⟩ := exists_square a b i ca cb
  obtain ⟨Ψ', p', c', e'⟩ := exists_square b a i.symm cb ca
  rw [inf_comm] at p'
  obtain ⟨τ, m, h⟩ := exists_aut_of_packs n p p' c c'
  exact ⟨τ, m, fun X j k => by rw [← e X k, h, e' X j]⟩

theorem exists_aut (n : C ≤ Neutral) (cop : C.IsCopyClosedClass) (a : IsPacking A) (b : IsPacking B) (ca : C A) (cb : C B) (r : R.Countable) :
    ∃ τ : Aut L, C (Aut.graph τ) ∧ ∀ X, On R X → Indep X A → Indep X B → τ • pack A X = pack B X := by
  obtain ⟨S, s, oa⟩ := exists_on A
  obtain ⟨T, t, ob⟩ := exists_on B
  obtain ⟨π, d⟩ := Site.exists_disjoint s (r.union (s.union t))
  have off {κ : Type} [Finite κ] {X : L.Sub κ} (o : On (R ∪ (S ∪ T)) X) : Indep X (perm π A) := ⟨_, o, On.compl (On.image oa π) d⟩
  obtain ⟨σ, c, e⟩ := exists_aut_of_indep n a (a.perm π) (off (On.inr (On.inl oa))) ca (cop.perm π ca)
  obtain ⟨τ, c', e'⟩ := exists_aut_of_indep n (a.perm π) b (off (On.inr (On.inr ob))).symm (cop.perm π ca) cb
  exact ⟨τ * σ, Class.HasMap.comp c' c, fun X o i j => by rw [mul_smul, e X i (off (On.inl o)), e' X (off (On.inl o)) j]⟩

end FiniteCoverTheory.Square.Build
