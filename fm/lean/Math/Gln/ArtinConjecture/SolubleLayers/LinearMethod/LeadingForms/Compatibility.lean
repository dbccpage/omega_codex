import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LeadingForms.Tower
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.Main
noncomputable section
namespace ArtinSoluble.L.SliceTheory
open Function Lines Expansion Lead.Groups
open Lead (full)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {M : Meas X} {O O' ι : Type} [CommRing O] [CommRing O']
  [Fintype ι] [DecidableEq ι] {L B : D.Layer} {Q Q' : Finset D.Probe} {S S' : LagrangianBundles.Lev D} {w : Place p} {Z : Set (Place p)}

theorem Meas.Layers.layerLeadingForm_eq_kuriharaNumber (hM : M.Layers) (s : L.Safe) (hQ : L.Splits Q) {K : Type} [Field K] {j : S.edge.𝔸 X.Λ →+* K} (inj : Injective j)
    (T : KuriharaNumbers.KuriharaLevel L.U) (h : S.S ⊆ T.S) (hR : D.pR ⊆ T.S) (g : AllGood D T.S) (t) (x) (e : x = antiTw X L.le_K T h) :
    ∃ c ≠ 0, ∀ J, j (M.layerLeadingForm S L Q t J) = c * (M.layerSystem t s).kurihara₂ (x.map j) (marks L Q) J := by
  subst e
  have l : (layerLevel X L S).S ⊆ T.S := Set.union_subset h ((X.level_subset L).trans hR)
  have ne {a : Iwasawa X.Λ (D.T S.S)} (n : a ≠ 0) : j (algebraMap _ _ a) ≠ 0 := by rwa [map_ne_zero_iff _ inj, map_ne_zero_iff _ (Edge.algebraMap_injective ..)]
  have key (x : KuriharaNumbers.BoundaryTwist D.B L.U X.Λ K) (th : (M.layerSystem t s).Thru x (marks L Q)) (hR : D.pR ⊆ x.T.S) (n : ∀ a ≠ 0, x.coef a ≠ 0) :
      ∃ c ≠ 0, ∀ J, (M.layerSystem t s).lead x (marks L Q) J = c * (M.layerSystem t s).kurihara₂ x (marks L Q) J := by
    have d (z) : x.coef (((M.layerSystem t s).H (marks L Q z).w).derivative.eval 1) ≠ 0 := n _ (by rw [hM.H_marks s hQ]; exact hM.derivative_ne _)
    refine ⟨_, ?_, th.lead_eq_prod_mul_kuriharaNumber (th.through (hM.kuriharaRichHypotheses_base (L := .of (lay s)) (b := false) x (fun _ m => hR (.inr m)) nofun t) fun z => (d z).isUnit)⟩
    exact Finset.prod_ne_zero_iff.2 fun z _ => by rw [th.cof_eq]; exact neg_ne_zero.2 (d z)
  have th := hM.layerSystem_through_anticyclotomicTwist s hQ t l g
  obtain ⟨c, c0, hc⟩ := key _ (th.map j) hR fun a n => (congrArg j (anti_coef L.le_K h a)).trans_ne (ne fun z => n (by simpa using congrArg (Iwasawa.aug X.Λ _) z))
  have e0 := ne (hM.layerEulerFactor_ne_zero s (S := S) (Z := T.S \ (layerLevel X L S).S) (fun w m => g w m.1) fun _ m => m.2)
  exact ⟨_, mul_ne_zero (inv_ne_zero e0) c0, fun J => by rw [mul_assoc, ← hc, th.lead_map, hM.lead_eq s hQ t l g, map_mul, inv_mul_cancel_left₀ e0]⟩

theorem Meas.Layers.blockForm_eq_kuriharaNumber (hM : M.Layers) (hQ : L.Splits Q) {K : Type} [Field K] {j : S.edge.𝔸 X.Λ →+* K} (inj : Injective j)
    (T : KuriharaNumbers.KuriharaLevel D.K) (h : S.S ⊆ T.S) (r : IsRamifiedLevel L T) {η : L.Gal →* K} (hη : IsPChar η) (t b) : ∃ c, ∀ J,
    ∑ g, j (hM.blkForm S L Q t J g) * (η g * (L.branchGal b g : ℤ)) =
      c * (M.baseFieldSystem t b).kurihara₂ (((antiTw X le_rfl T h).map j).mul (ofGal L η)) (fun q : Q => q.1.toMarked) J := by
  obtain ⟨c, c0, hc⟩ := hM.blkForm_at hQ h r inj hη t b
  have one (q : D.Probe) : ((antiTw X le_rfl T h).map j).ch q.φ = 1 := (congrArg j (antiTw_ch_probe_eq_one h q)).trans j.map_one
  have ne (a) (n : a ≠ 0) : ((antiTw X le_rfl T h).map j).coef a ≠ 0 := (congrArg j (anti_coef le_rfl h a)).trans_ne <| by
    rw [map_ne_zero_iff _ inj, map_ne_zero_iff _ (Edge.algebraMap_injective ..)]
    exact fun z => n (by simpa using congrArg (Iwasawa.aug X.Λ _) z)
  replace r : IsRamifiedLevel L ((antiTw X le_rfl T h).map j).T := r
  generalize (antiTw X le_rfl T h).map j = x at *
  have th := hM.baseFieldSystem_through_mul_ofGal hQ r one t b hη
  have := th.lead_eq_prod_mul_kuriharaNumber (th.through (hM.kuriharaRichHypotheses_base (L := .K) (b := b) (x.mul (ofGal L η)) (fun _ m => r.1 (.inr m)) (fun _ => rfl) t) fun q => by
    rw [KuriharaNumbers.BoundaryTwist.coef_mul (hη.isFin r.2.1), hM.heckePolynomial_eq_of_testPlace]; exact (ne _ (hM.derivative_ne _)).isUnit)
  exact ⟨_, fun J => ((eq_inv_mul_iff_mul_eq₀ c0).2 ((hc J).symm.trans (this J))).trans (mul_assoc _ _ _).symm⟩

theorem Meas.Layers.fits (hM : M.Layers) : M.Fits hM.tower := by
  intro S T h L s Q _ hQ u K _ j inj t
  have hR : D.pR ⊆ T.S := Set.union_subset T.lv.level.pPlaces_subset T.R_subset
  have a := hM.layerLeadingForm_eq_kuriharaNumber s hQ inj (T.lv.res L.le_K) h hR T.good t _ (anti_res le_rfl h L.le_K)
  have b (η k) := hM.blockForm_eq_kuriharaNumber hQ inj T.lv h ⟨hR, u, T.good⟩ (η := η) k t
  rw [show antiTw X le_rfl T.lv h = ⟨T.lv, proj X h⟩ from rfl] at a b
  generalize proj X h = f at a b ⊢
  exact ⟨a, fun _ _ η k e => b η ⟨k, e⟩ _⟩

end ArtinSoluble.L.SliceTheory
