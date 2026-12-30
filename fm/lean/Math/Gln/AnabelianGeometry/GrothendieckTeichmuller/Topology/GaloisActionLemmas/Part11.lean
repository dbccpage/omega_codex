import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Topology

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def FibreProductFst (h : C(X, Y)) {V : Type} [TopologicalSpace V] (q : C(V, Y)) :
    C({w : X × V // h w.1 = q w.2}, X) := ⟨fun w => w.1.1, by fun_prop⟩

def FibreProductSnd (h : C(X, Y)) {V : Type} [TopologicalSpace V] (q : C(V, Y)) :
    C({w : X × V // h w.1 = q w.2}, V) := ⟨fun w => w.1.2, by fun_prop⟩

theorem comp_fibreProductSnd (h : C(X, Y)) {V : Type} [TopologicalSpace V] (q : C(V, Y)) :
    q.comp (FibreProductSnd h q) = h.comp (FibreProductFst h q) := by
  ext w; exact w.2.symm
end

theorem pathRel_profinitePathMap (c1 : C1) (c2 : C2) (r2 : R2) (r3 : R3) {X Y X' Y' : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
    {τ : ℂ ≃+* ℂ} {t : X ≃ X'} {u : Y ≃ Y'} {O : Subalgebra ℂ C(X, ℂ)}
    {O' : Subalgebra ℂ C(X', ℂ)} {Q : Subalgebra ℂ C(Y, ℂ)} {Q' : Subalgebra ℂ C(Y', ℂ)}
    {E : G X →ₜ* G X'} {h : C(X, Y)} {h' : C(X', Y')} (hO : ConjugateVarietyPair τ t O O') (hQ : ConjugateVarietyPair τ u Q Q')
    (hE : IsGaloisTransport τ t O O' E) (hm : Mor O Q h) (hh : ∀ x, h' (t x) = u (h x))
    (x y : X) (g : G X) (hg : g ∈ P x y) :
    Rel τ u Q Q' (h x) (h y) (profinitePathMap h g) (profinitePathMap h' (E g)) := by
  refine ⟨?_, ?_⟩
  · have := P.map h' (hE x y g hg).1
    rwa [hh, hh] at this
  · intro V V' _ _ q q' φ hc r s hr hs hmv
    have hp : IsFiniteCovering (FibreProductFst h q) := (c2 Y V X q h hc.l (FibreProductFst h q) (fun _ => rfl)).1
    obtain ⟨Z', _, p'', ψ, hψ⟩ := r2 X _ X' τ t O O' (FibreProductFst h q) hO hp
    let z0 : {w : X × V // h w.1 = q w.2} := ⟨(x, r), hr.symm⟩
    let z1 : {w : X × V // h w.1 = q w.2} := ⟨(y, s), hs.symm⟩
    have hmz : MovesInCover (FibreProductFst h q) g z0 z1 := by
      obtain ⟨s', ⟨hs'1, hs'2⟩, -⟩ := c1 X _ (FibreProductFst h q) hp z0 y g hg
      obtain ⟨α, hα, hαg⟩ := hs'2
      have hq : profinitePathMap h g ∈ P (q r) (h y) := hr ▸ P.map h hg
      obtain ⟨v, -, hv⟩ := c1 Y V q hc.l r (h y) (profinitePathMap h g) hq
      have e1 : FibreProductSnd h q s' = s := by
        have a := hv (FibreProductSnd h q s') ⟨?_, ?_⟩
        · have b := hv s ⟨hs, hmv⟩
          exact a.trans b.symm
        · have := s'.2
          change h s'.1.1 = q s'.1.2 at this
          change q s'.1.2 = h y
          rw [← this]; exact congrArg h hs'1
        · refine ⟨profinitePathMap (FibreProductSnd h q) α, P.map (FibreProductSnd h q) hα, ?_⟩
          rw [← profinitePathMap_comp, comp_fibreProductSnd, profinitePathMap_comp, hαg]
      have e2 : s' = z1 := Subtype.ext (Prod.ext hs'1 e1)
      rw [← e2]
      exact ⟨α, hα, hαg⟩
    have hmv'' := (hE x y g hg).2 _ Z' (FibreProductFst h q) p'' ψ hψ z0 z1 rfl rfl hmz
    obtain ⟨β, hβ, hβg⟩ := hmv''
    let k'' : C(Z', V') := ⟨fun w => φ (FibreProductSnd h q (ψ.symm w)),
      r3 X Y X' Y' _ V Z' V' τ t u O O' Q Q' (FibreProductFst h q) p'' ψ q q' φ h (FibreProductSnd h q)
        hQ.r hψ hc hm (fun w => w.2.symm)⟩
    refine ⟨profinitePathMap k'' β, ?_, ?_⟩
    · convert P.map k'' hβ using 2 <;> simp [k'', z0, z1, FibreProductSnd]
    · rw [← profinitePathMap_comp, ← hβg, ← profinitePathMap_comp]
      have ek : q'.comp k'' = h'.comp p'' := by
        ext w
        change q' (φ (FibreProductSnd h q (ψ.symm w))) = h' (p'' w)
        rw [hc.projComm]
        have e3 : q (FibreProductSnd h q (ψ.symm w)) = h (FibreProductFst h q (ψ.symm w)) := (ψ.symm w).2.symm
        rw [e3, ← hh, ← hψ.projComm, ψ.apply_symm_apply]
      rw [ek]

theorem galoisThirdImplication_holds : galoisTopologyStatement5 := by
  intro c1 c2 _ r2 r3 g1 X Y X' Y' _ _ _ _ τ t u O O' Q Q' E F h h' hO hQ hE hF hm hh
  have key : (profinitePathMap h').comp E = F.comp (profinitePathMap h) := G.ext fun x y p => by
    have hg := cls_mem p
    obtain ⟨g0, -, uniq⟩ := g1 Y Y' τ u Q Q' hQ (h x) (h y) (profinitePathMap h (cls p)) (P.map h hg)
    have a := pathRel_profinitePathMap c1 c2 r2 r3 hO hQ hE hm hh x y _ hg
    have b := hF (h x) (h y) _ (P.map h hg)
    exact (uniq _ a).trans (uniq _ b).symm
  intro g
  exact DFunLike.congr_fun key g

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
