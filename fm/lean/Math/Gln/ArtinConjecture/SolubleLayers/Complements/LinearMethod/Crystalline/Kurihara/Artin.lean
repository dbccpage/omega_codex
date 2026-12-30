import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Kurihara.Artin
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Crystalline.Artin.Jet
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Crystalline.Kurihara.ArtinLeadingTerm
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Crys.Root.Zeta
variable {p : ℕ} [Fact p.Prime] {C A n : Type} [NontriviallyNormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [Fintype n] [DecidableEq n]
  {R : Root p C A} {D D' : Setting p} {Z : R.Zeta D} {Z' : R.Zeta D'} {L : R.Level D} {L' : R.Level D'}

open ArtinFormalism₂

theorem IsBC.artin (h : Z.IsBC Z') (st : R.IsStep D D') (E : L.geo.Step L'.geo) {K K'} (k : Z.IsKurihara₂ L K) (k' : Z'.IsKurihara₂ L' K') :
    E.Artin K K' := by
  intro χ fine w hw iw
  have (B : Base p) : Fam.IsIso B := ⟨fun z => (Set.ext_iff.1 B.range_ι z).trans (exists_congr fun _ => eq_comm)⟩
  choose dn s U link atv using ArtinFormalism₂.exists_link L L' E.le
  obtain ⟨f, sum, split⟩ := exists_split E (Z.frames L) (Z'.frames L') χ U fine (atv _ rfl).1 (atv _ rfl).2.1 (atv _ rfl).2.2
  obtain ⟨Y, good, same⟩ := exists_all (Z.frames L) fine.gen
  have zero (w : L.site.Pos A) (a : ∀ k, w k ∈ L.site.Z k.1 χ) (b : LinearIndependent C (L.site.vec₀ w)) :
      (Y w).pos (Z.frames L) (tw E χ (0 : Fin p)) = w := by rw [Fin.val_zero, tw_zero]; exact (good w a b).2
  refine ⟨fun k => (Y w).pos (Z.frames L) (tw E χ k), _, zero w hw iw, split _ (good w hw iw).1, fun y hy iy eq => ?_⟩
  replace same (k : Fin p) (ne : k ≠ 0) (b : L.site.β) : Y w _ (hi b (tw E χ k _)) = Y y _ _ := same w y _ _ fun i e l => .symm <| eq ⟨(b.1, i), l⟩ fun v => by
    have e := (congrFun (tw_zero E χ) _).trans (hi_inj (tw_pow E χ k) e).2
    rw [show b.1 = _ from v] at e
    exact ne (tw_inj E χ E.ω_σ (DFunLike.congr_fun e.symm _))
  rw [(Function.update_eq_iff (g := fun k : Fin p => (Y y).pos (Z.frames L) (tw E χ k))).2
    ⟨(zero y hy iy).symm, fun k ne => by funext l; dsimp only [All.pos]; rw [same k ne]⟩]
  refine ⟨_, split _ (good y hy iy).1, fun n _ _ Q hQ hQ' => ?_⟩
  have lead (w : L.site.Pos A) (a : ∀ k, w k ∈ L.site.Z k.1 χ) (b : LinearIndependent C (L.site.vec₀ w)) :
      Z.IsLead L Q χ (Multivectors.AllPos.at (Y w) _) (K.D Q χ w) := by
    conv => enter [-1, 2]; rw [← (good w a b).2]
    exact k n Q hQ χ fine.gen _ _ (lies Z fine.gen fun l => Y w _ _ l.2)
  have lead' (w) := k' _ _ hQ' _ fine.gen' _ _ (lies Z' fine.gen' (f (Y w)))
  have eB := L'.B_eq.trans L.B_eq.symm
  have eW := L'.basic_eq.trans L.basic_eq.symm
  have : D.B.Over D'.K.toSubgroup := eB ▸ inferInstance
  obtain ⟨eV, laws, ⟨j, hj, bc⟩, mu⟩ := h
  refine lead_swap laws ?_ st E fine (fun S sub prim ψ hψ => ?_) hQ hQ' (lead w hw iw) (lead y hy iy) (lead' w) (lead' y) <;>
    clear lead lead' split k k' K K' good zero atv hQ hQ' <;> rcases D' with ⟨D', B, W⟩ <;> obtain rfl : B = D.B := eB <;> obtain rfl : W = D.basic := eW
  · rw [eq_of_heq eV]; exact laws
  have lv : Fact (IsLevel D'.K.toSubgroup S.S) := ⟨S.level.mono E.le⟩
  obtain ⟨T, hT⟩ := Z'.prim ⟨_, lv.1⟩
  have sub₀ := L.geo.sub.trans (E.sub.trans (E.sub₁.trans sub))
  refine jet_swap (B := D.B) (W := D.basic) (eq_of_heq eV) Z.mv Z'.mv R.point laws.isU E.le j hj bc mu (Z.carries.has _ sub₀) (Z'.carries.has _ (E.T₀_eq.le.trans sub₀))
    (Z.wide L (E.sub.trans (E.sub₁.trans sub))) (Z'.wide L' (T := ⟨_, lv.1⟩) (E.sub₁.trans sub)) prim ⟨T.S, ⟨T.level⟩, hT⟩ ?_ E.ω E.ker E.pow E.ω_σ
    (fun w h => E.unr w (h <| sub ·)) ψ (fun k v i => hi (S := L.site) (v, Z.σ v i) (tw E χ k v)) (fun k v i x => ?_)
    (fun k v i => PowAgreesWithGeneralTwist.off (S := L.site) (b := (v, _)) ⟨χ, fine.gen, tw_pow E χ k⟩) (Z.δ L χ) (by rw [Fin.val_zero, tw_zero]; rfl)
    (Z'.δ L' (χ.comp E.φ)) (fun v i x => ?_) (fun v i => CrystallineBlocks.off_gen (S := L'.site) (b := (v, _)) (fine.gen'.2 v))
    (fun Y a => f Y ⟨(a.1, Z'.σ a.1 a.2.1), a.2.2⟩) (fun a => ?_) (Y w) (Y y) fun k ne => funext fun a => congrFun (same k ne (a.1, _)) _
  · rintro v w s ⟨l, hl, e⟩ i
    obtain ⟨U, -⟩ := exists_under L L' E.le (w := w) hl e
    refine ⟨(Z.σ v).symm (U.vert (Z'.σ w i)), ?_⟩
    rw [base_eq Z L, base_eq Z' L', Equiv.apply_symm_apply]
    exact ⟨Blk.conj_mem U.hj, fun x => Matrix.ext fun _ _ => U.δ_eq _ x⟩
  · rw [base_eq Z L, hψ]
    exact congrArg (fun c : Cˣ => _ * algebraMap C A c) (tw_apply E χ k _)
  · rw [base_eq Z' L']
    refine congrArg (fun c : Cˣ => _ * algebraMap C A c) ((congrArg χ ((U v).π_eq E _)).trans ((hψ _ _).symm.trans ?_))
    refine .trans ?_ (congrArg (fun g => ψ (toCl _ _ g)) (Subtype.ext ((U v).dec _).symm))
    simp only [map_mul, map_inv, mul_inv_cancel_comm]
  · obtain ⟨c, k, l, e⟩ := sum ⟨(a.1, Z'.σ a.1 a.2.1), a.2.2⟩
    obtain ⟨i, h, e⟩ := (Z.σ (dn a.1)).surjective.exists.1 e
    exact Set.mem_of_eq_of_mem (funext e) (Submodule.smul_mem _ c (Submodule.subset_span ⟨dn a.1, s a.1, k, i, l, h, link a.1, rfl⟩))

end ArtinSoluble.L.Crys.Root.Zeta
