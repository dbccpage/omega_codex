import Gln.ArtinConjecture.AllFields.GammaSpaces.CyclicTower.ShiftsAndRoofs
import Gln.ArtinConjecture.AllFields.GammaSpaces.CyclicTower.WreathProduct
import Gln.ArtinConjecture.AllFields.GammaSpaces.TateEquivalence.Straightening
import Gln.ArtinConjecture.AllFields.GammaSpaces.Equivariant.FreeCells
import Gln.ArtinConjecture.AllFields.GammaSpaces.Equivariant.Induction
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel

open Multiplicative
open SemidirectProduct (inl inr rightHom)
variable {p : ℕ} [Fact p.Prime] {κ : Type} [Field κ] [CharP κ p] [PerfectRing κ p] {S : Type} [Finite S] {n : ℕ}

namespace Ladder
variable (L : Ladder S p κ n)

def Good {k : ℕ} (B : UnitsActionSSetDiagram κ (SingleObj (LayerGroup S (p ^ k)))) (j : ℕ) (hj : j ≤ k) : Prop :=
  ∃ M, ∀ (Λ R : Type) [CommGroup Λ] [CommRing R] (ρ : Λ →* Lat S (p ^ j)) (χ : κˣ →* R), IsTeich p χ →
    Shifted M (fun i => (inl.comp ρ).toFunctor ⋙ homologyDiagram ((diagramTwistedChains χ _).obj (L.X j)) i)
      (fixedLocusHomology χ B (inr (ofAdd ((p ^ j : ℕ) : ZMod (p ^ k)))) (inl.comp ((Lat.incl S (pow_dvd_pow p hj)).comp ρ)))

def Built (k : ℕ) : Prop :=
  ∃ (N : ℕ) (Φ : SingleObj (Multiplicative (ZMod (p ^ k))) ⥤ GSp ⥤ GSp) (B : UnitsActionSSetDiagram κ (SingleObj (LayerGroup S (p ^ k)))), IsShift p κ N Φ ∧
    Tr.FinDim (space B) ∧ Models p B ((kap κ (rightHom.toFunctor ⋙ Φ)).obj (L.X k)) ∧ ∀ j hj, L.Good B j hj

theorem built_of_approx (hp : p ≠ 2) {k N : ℕ} {Φ : SingleObj (Multiplicative (ZMod (p ^ k))) ⥤ GSp ⥤ GSp} (hΦ : IsShift p κ N Φ)
    {Y : UnitsActionSSetDiagram κ (SingleObj (LayerGroup S (p ^ k)))} (hY : Tr.FinDim (space Y))
    (h : Approx p (cyc (inr (ofAdd ((p ^ (k - 1) : ℕ) : ZMod (p ^ k))))) Y ((kap κ (rightHom.toFunctor ⋙ Φ)).obj (L.X k)))
    (good : ∀ j (hj : j < k), L.Good Y j hj.le) : L.Built k := by
  have h' : Approx p (𝟭 _) Y ((kap κ (rightHom.toFunctor ⋙ Φ)).obj (L.X k)) := by
    obtain ⟨Z, f, s, hs, hf⟩ := h
    refine ⟨Z, f, s, hs, ?_⟩
    generalize diagramTwistedChains (Units.coeHom κ) (SingleObj (LayerGroup S (p ^ k))) = F at *
    exact coneFiniteProjDim_of_whiskerLeft_cyc (F.map f) hf
  obtain ⟨a, B, hB, hm, M, hM⟩ := h'.exists_model hp hY
  obtain ⟨N', Ψ, hΨ, hm⟩ : ∃ (N' : ℕ) (Ψ : SingleObj (Multiplicative (ZMod (p ^ k))) ⥤ GSp ⥤ GSp), IsShift p κ N' Ψ ∧
      Models p B ((kap κ (rightHom.toFunctor ⋙ Ψ)).obj (L.X k)) :=
    ⟨_, _, hΦ.andThen ((isShift_susp p κ _ 1).iteratedSuspension a), by rwa [kap_andThen, kap_const]⟩
  refine ⟨N', Ψ, B, hΨ, hB, hm, fun j hj => ?_⟩
  rcases hj.lt_or_eq with hlt | rfl
  · obtain ⟨M', hM'⟩ := good j hlt
    refine ⟨M' + M, fun Λ R _ _ ρ χ hχ => (hM' Λ R ρ χ hχ).trans (hM _ (fun e => ?_) Λ R _ (fun t => LayerGroup.commute _ _) χ hχ)⟩
    have : ((p ^ j : ℕ) : ZMod (p ^ k)) = 0 := congrArg (fun x : LayerGroup S (p ^ k) => x.right.toAdd) e
    rw [ZMod.natCast_eq_zero_iff, Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt] at this
    omega
  · refine ⟨N', fun Λ R _ _ ρ χ hχ => ?_⟩
    rw [ZMod.natCast_self, ofAdd_zero, map_one, show (Lat.incl S (pow_dvd_pow p hj)).comp ρ = ρ from MonoidHom.ext fun _ => Lat.incl_self _ _]
    exact ((hΨ.hmg rightHom.toFunctor (L.X j) χ hχ).res _).of_iso (hm.fixedLocusHomology_iso hχ _)

theorem built_zero (hp : p ≠ 2) : L.Built 0 := by
  refine L.built_of_approx hp isShift_id (Y := emptySet κ _) finDim_emptySet ?_ fun j hj => absurd hj j.not_lt_zero
  rw [kap_const, Functor.comp_id, Nat.zero_sub, ZMod.natCast_self, ofAdd_zero, map_one]
  exact approx_emptySet (L.isMod 0 n.zero_le)

theorem built_succ (hp : p ≠ 2) {k : ℕ} (hk : k < n) (h : L.Built k) : L.Built (k + 1) := by
  obtain ⟨N, Φ, B, hΦ, hB, hm, good⟩ := h
  have hΦ' := hΦ.comap (cycMap (step p k)).toFunctor
  obtain ⟨N', Ψ, hΨ, Z, f, s, hs, hf⟩ := (hΦ'.linked rightHom.toFunctor _ _ _ (Mid.orderOf_c p k) (L.linked k hk)).straighten
  have h1 := (hm.res (Mid.down S (step p k)).toFunctor).approx (cyc (Mid.c S (step p k)))
  rw [restriction_kap (Ψ := rightHom.toFunctor ⋙ (cycMap (step p k)).toFunctor ⋙ Φ) (Mid.down S (step p k)).toFunctor
    (rightHom.toFunctor ⋙ Φ) _ rfl] at h1
  have h2 := h1.approx_of_roof f s hs hf
  rw [← kap_andThen, ← restriction_kap (Ψ := rightHom.toFunctor ⋙ andThen ((cycMap (step p k)).toFunctor ⋙ Φ) Ψ)
    (Mid.up S (step p k)).toFunctor (rightHom.toFunctor ⋙ andThen ((cycMap (step p k)).toFunctor ⋙ Φ) Ψ) _ rfl] at h2
  obtain ⟨Y, hY, hA, hfix⟩ := h2.induce _ (Mid.up_injective _) _ (Mid.orderOf_c p k) (Mid.mem_range _) hB
  refine L.built_of_approx hp (hΦ'.andThen hΨ) hY hA fun j hj => ?_
  have hj : j ≤ k := by omega
  obtain ⟨M, hM⟩ := good j hj
  refine ⟨M, fun Λ R _ _ ρ χ hχ => (hM Λ R ρ χ hχ).of_iso fun i => ?_⟩
  have e1 : (Mid.up S (step p k)).comp (inl.comp ((Lat.incl S (pow_dvd_pow p hj)).comp ρ)) =
      inl.comp ((Lat.incl S (pow_dvd_pow p (hj.trans k.le_succ))).comp ρ) :=
    MonoidHom.ext fun t => (Mid.up_inl _ _).trans (congrArg inl (Lat.incl_incl _ _ _))
  have e2 : (Mid.down S (step p k)).comp (inl.comp ((Lat.incl S (pow_dvd_pow p hj)).comp ρ)) =
      inl.comp ((Lat.incl S (pow_dvd_pow p hj)).comp ρ) := MonoidHom.ext fun t => SemidirectProduct.ext rfl (map_one (cycMap _))
  have e3 : Mid.down S (step p k) (inr (ofAdd ((p ^ j : ℕ) : ZMod _))) = inr (ofAdd ((p ^ j : ℕ) : ZMod _)) :=
    SemidirectProduct.ext rfl (congrArg ofAdd (map_natCast (ZMod.castHom (step p k) (ZMod (p ^ k))) _))
  obtain ⟨e⟩ := hfix _ (Mid.c_mem _ (pow_dvd_pow p hj)) Λ (inl.comp ((Lat.incl S (pow_dvd_pow p hj)).comp ρ)) fun t =>
    Commute.of_map (Mid.up_injective (step p k)) (by rw [Mid.up_inr, ← MonoidHom.comp_apply (Mid.up S _), e1]; exact LayerGroup.commute _ _)
  rw [fixDiag_res, e1, e2, e3, Mid.up_inr] at e
  exact ⟨Functor.isoWhiskerRight e _⟩

theorem built (hp : p ≠ 2) (k : ℕ) (hk : k ≤ n) : L.Built k := by
  induction k
  · exact L.built_zero hp
  · rename_i k ih
    exact L.built_succ hp hk (ih (by omega))

end Ladder

def towerOf (B : UnitsActionSSetDiagram κ (SingleObj (LayerGroup S (p ^ n)))) (hB : Tr.FinDim (space B)) : Tr.Tower p κ n (Lat.rot S (p ^ n) (.ofAdd 1)) where
  X := space B
  finDim := hB
  g := act B (inr (ofAdd 1))
  ρ := (act B).comp inl
  g_pow := by rw [← map_pow, ← map_pow, ofAdd_one_pow, ZMod.natCast_self, ofAdd_zero, map_one, map_one]
  σ_pow := by rw [← map_pow, ofAdd_one_pow, ZMod.natCast_self, ofAdd_zero, map_one]
  conj t := by
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← map_mul, ← map_mul, SemidirectProduct.inl_aut, map_inv, inv_mul_cancel_right]

theorem exists_addEquiv_asModule {Λ R : Type} [CommGroup Λ] [CommRing R] {C : Type*} [Category* C] (G : C ⥤ ModuleCat.{0} R) {X : C}
    (ρ : Λ →* End X) (V : Representation R Λ (G.obj X)) (hV : V = (ModuleCat.endRingEquiv _).toMonoidHom.comp ((G.mapEnd X).comp ρ))
    (F : SingleObj Λ ⥤ ModuleCat.{0} R) (u : F ≅ SingleObj.functor ρ ⋙ G) : ∃ e : F.obj (.star _) ≃+ ModuleCat.of (MonoidAlgebra R Λ) V.asModule,
      ∀ (t : Λ) (r : R) x, e (r • F.map (X := .star _) (Y := .star _) t x) = MonoidAlgebra.single t r • e x := by
  refine ⟨(u.app _).toLinearEquiv.toAddEquiv, fun t r x => Eq.trans ?_ (Representation.single_smul V r t _).symm⟩
  subst hV
  exact ((u.hom.app _).hom.map_smul r _).trans (congrArg (r • ·) (NatTrans.naturality_apply u.hom (X := .star _) (Y := .star _) t x))

theorem _root_.ArtinAllFields.Tr.Tower.exists_addEquiv_fixDiag {Λ R : Type} [CommGroup Λ] [CommRing R] {σ : MulAut Λ} (T : Tr.Tower p κ n σ)
    (φ : WittVector p κ →+* R) (k i : ℕ) (F : SingleObj Λ ⥤ ModuleCat.{0} R)
    (u : F ≅ fixDiag (T.g ^ p ^ k) (T.ρ.comp (Tr.layerNorm p n σ k)) ⋙ Tr.Hmg ((φ : WittVector p κ →* R).comp (Tr.teichRoot p κ (n - k))) i) :
    ∃ e : F.obj (.star _) ≃+ T.H φ k i, ∀ (t : Λ) (r : R) x,
      e (r • F.map (X := .star _) (Y := .star _) t x) = MonoidAlgebra.single t r • e x := by
  rw [fixDiag, dif_pos (by exact T.commute k)] at u
  exact exists_addEquiv_asModule _ (T.act k) (T.rep φ k i) rfl F u

theorem Ladder.exists_tower (hp : p ≠ 2) (L : Ladder S p κ n) :
    ∃ T : Tr.Tower p κ n (Lat.rot S (p ^ n) (.ofAdd 1)), ∀ k ≤ n, ∃ N,
      ∀ (j : ℕ) (R : Type) [CommRing R] (φ : WittVector p κ →+* R), Function.Surjective φ →
        RingHom.ker φ = Ideal.span {(p : WittVector p κ) ^ j} → (∀ i < N, Subsingleton (T.H φ k i)) ∧
          ∀ i, IsTwistedHomology (fun a => φ (Tr.teichRoot p κ (n - k) a)) (L.layer k) (p ^ j) i (T.H φ k (i + N)) := by
  obtain ⟨-, -, B, -, hB, -, good⟩ := L.built hp n le_rfl
  refine ⟨towerOf B hB, fun k hk => ?_⟩
  obtain ⟨N, hN⟩ := good k hk
  refine ⟨N, fun j R _ φ hφ hker => ?_⟩
  let fr : WittVector p κ ≃+* WittVector p κ := (WittVector.frobeniusEquiv p κ).symm ^ (n - k)
  let χ := (φ : WittVector p κ →* R).comp (Tr.teichRoot p κ (n - k))
  have hχ : IsTeich p χ := ⟨⟨j, by
    rw [← map_natCast φ, ← map_pow, ← RingHom.mem_ker, hker]; exact Ideal.mem_span_singleton_self _⟩, φ.comp fr.toRingHom, fun _ => rfl⟩
  have h := hN _ R (Lat.norm S (p ^ k) (p ^ n)) χ hχ
  unfold fixedLocusHomology at h
  rw [← layerNorm_rot p hk, ← ofAdd_one_pow, map_pow, map_pow] at h
  refine ⟨fun i hi => ?_, fun i => ?_⟩
  · obtain ⟨e, -⟩ := (towerOf B hB).exists_addEquiv_fixDiag φ k i _ (Iso.refl _)
    exact e.toEquiv.subsingleton_congr.1 (ModuleCat.subsingleton_of_isZero ((h.1 i hi).obj (.star _)))
  · obtain ⟨e, he⟩ := (towerOf B hB).exists_addEquiv_fixDiag φ k (i + N) _ (twistedHomologyRestrictIso χ _ (L.X k) i ≪≫ (h.2 i).some.symm)
    obtain ⟨e', he'⟩ := ((L.isMod k hk).isMod_restrict (inl.comp (Lat.norm S (p ^ k) (p ^ n))).toFunctor).exists_addEquiv (χ := χ) j
      (φ.comp fr.toRingHom) (hφ.comp fr.surjective) (by
        ext x
        show fr x ∈ RingHom.ker φ ↔ _
        rw [hker, Ideal.mem_span_singleton, Ideal.mem_span_singleton, ← map_dvd_iff fr (b := x), map_pow, map_natCast]) (fun _ => rfl) i
    exact ⟨(e' _).trans e, fun t a x => (congrArg e (he' (i := .star _) (i' := .star _) t a x)).trans (he t _ _)⟩

end ArtinAllFields.GammaSpaceModel
