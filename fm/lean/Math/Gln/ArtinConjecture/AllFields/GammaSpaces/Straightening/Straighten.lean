import Gln.ArtinConjecture.AllFields.GammaSpaces.TateEquivalence.Cospan
open CategoryTheory Limits
noncomputable section
namespace ArtinAllFields.GammaSpaceModel
open Lim

variable {p N : ℕ} {G κ I : Type} [Group G] [Field κ] [SmallCategory I] (ρ : Rho G N)

lemma SphereStraightening.apply_curry {C K : Type*} [Category* C] [Category* K] (E : C × K ⥤ C) (q : I ⥤ K) (X : I ⥤ C) :
    (apply (q ⋙ (Functor.curry.obj E).flip)).obj X = X.prod' q ⋙ E :=
  Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq <|
    (E.map_comp _ _).symm.trans (congrArg E.map (Prod.ext (Category.comp_id (X.map f)) (Category.id_comp (q.map f))))

lemma Rho.kap_eq (q : I ⥤ SingleObj G) (X : KSp κ I) : (kap κ (q ⋙ (Functor.curry.obj ρ.E).flip)).obj X = (twistAlong ρ.E q).obj X :=
  SphereStraightening.apply_curry ρ.E (CategoryTheory.Prod.fst _ _ ⋙ q) X

attribute [local irreducible] H IsTateEquivalence diagramTwistedChains

variable [Fact p.Prime] [CharP κ p] [PerfectRing κ p]

theorem Rho.isShift : IsShift p κ N (Functor.curry.obj ρ.E).flip where
  eqv k X Y f h := Lim.isEqv_iff_isIso.2 fun i => by
    rcases lt_or_ge i N with hi | hi
    · exact ((ρ.sh p).low i hi (X, k)).isIso ((ρ.sh p).low i hi (Y, k)) _
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
      exact (NatIso.isIso_map_iff ((ρ.shifted (ZMod p)).2 j).some ((Prod.sectL _ k).map f)).2 (Lim.isEqv_iff_isIso.1 h j)
  linked q c X Y _ h := by rw [ρ.kap_eq, ρ.kap_eq]; exact ρ.linked q h
  hmg q X χ hχ := by rw [ρ.kap_eq]; exact ρ.hmg q X hχ

theorem SphereStraightening.straighten {S : Type} [Finite S] {k : ℕ} {X Y : KSp κ (SingleObj (Mid S (step p k)))}
    (h : Linked p (fun _ : Unit => cyc (Mid.c S (step p k))) X Y) :
    ∃ (N : ℕ) (Φ : SingleObj (Multiplicative (ZMod (p ^ (k + 1)))) ⥤ GSp ⥤ GSp), IsShift p κ N Φ ∧
      ∃ (Z : KSp κ _) (f : X ⟶ Z) (s : (kap κ (SemidirectProduct.rightHom.toFunctor ⋙ Φ)).obj Y ⟶ Z), stableHomologyEquivalences p _ s ∧
        ConeFiniteProjDim (Functor.whiskerLeft (cyc (Mid.c S (step p k))) ((diagramTwistedChains (Units.coeHom κ) _).map f)) := by
  obtain rfl | ⟨hX, hY⟩ : X = Y ∨ IsMod p X ∧ IsMod p Y := by
    induction h with
    | refl => exact .inl rfl
    | symm _ _ _ a => exact a.imp Eq.symm And.symm
    | trans _ _ _ _ _ a b => rcases a with rfl | a; exacts [b, .inr (b.elim (· ▸ a) fun b => ⟨a.1, b.2⟩)]
    | rel _ _ h => exact .inr ⟨h.1, h.2.1⟩
  · have w : stableHomologyEquivalences p _ (𝟙 X) := (stableHomologyEquivalences p _).id_mem X
    refine ⟨0, _, isShift_id, ?_⟩
    rw [kap_const, Functor.comp_id]
    exact ⟨X, 𝟙 X, 𝟙 X, w, finPd_of_quasiIso fun _ => quasiIso_twistedChainDiagram_map w _⟩
  obtain ⟨d, hd⟩ := hX.bounded
  obtain ⟨r, hr⟩ := exists_twistBound p S k
  obtain ⟨ρ⟩ := nonempty_rho_mul (Multiplicative (ZMod (p ^ (k + 1)))) (d + r + 1)
  obtain ⟨Z, f, s, hs, t⟩ : ∃ (Z : KSp κ _) (f : X ⟶ Z) (s : (twistAlong ρ.E SemidirectProduct.rightHom.toFunctor).obj Y ⟶ Z),
      stableHomologyEquivalences p _ s ∧ TateEqv p (cyc (Mid.c S (step p k))) f := by
    obtain ⟨Z, f, s, hs, t⟩ := hr κ (d := d) ρ (hX.isMod_restrict (CategoryTheory.Prod.snd ℕ _)) (fun n hn _ => hd n hn _) (by omega)
      (link_map (scalarDiagramRestriction κ (CategoryTheory.Prod.snd ℕ _)) (fun _ h => h.isMod_restrict _)
        (fun _ _ f _ _ t _ => (tateEqv_def _ _).2 ((tateEqv_def _ f).1 (t ()) :)) h)
    exact ⟨(scalarDiagramRestriction κ (Prod.sectR 0 _)).obj Z, (scalarDiagramRestriction κ (Prod.sectR 0 _)).map f, (scalarDiagramRestriction κ (Prod.sectR 0 _)).map s, fun _ => hs _,
      (tateEqv_def _ _).2 ((tateEqv_def _ f).1 (t 0) :)⟩
  have c : Nat.card (Subgroup.zpowers (Mid.c S (step p k))) = p := (Nat.card_zpowers _).trans (Mid.orderOf_c p k)
  have := Nat.finite_of_card_ne_zero (c.trans_ne (Fact.out : p.Prime).ne_zero)
  refine ⟨_, _, ρ.isShift, ?_⟩
  rw [ρ.kap_eq]
  exact ⟨Z, f, s, hs, (tateEqv_iff _ (.of_card (c.trans (pow_one p).symm)) hX ((isMod_iff_of_weakEquiv hs).1 (ρ.isMod _ hY)) f).1 t⟩

end ArtinAllFields.GammaSpaceModel
