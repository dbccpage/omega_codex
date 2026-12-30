import Gln.ArtinConjecture.AllFields.BaseChange.Main.InitialPointDefs
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.Level
import Gln.ArtinConjecture.AllFields.BaseChange.Main.InitialPoints
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.TwoTowers
import Gln.ArtinConjecture.AllFields.BaseChange.Main.Map
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.AllFields.Monodromy.PointsAndMoments
noncomputable section
namespace ArtinAllFields.BaseChange₃.JBaseChange
open ArtinSoluble Iwasawa Fld IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T : F.Lev} {n N : ℕ} {O R : Type} [CommRing O] [IsCoef p O]
  [CommRing R] [IsLocalRing R]

theorem torMap_emb {V : F'.Lev} (f : V.H →ₜ* S.H) (i : Fin N) (a : V.H) : torMap N f (V.emb i a) = S.emb i (f a) :=
  funext fun j => Pi.apply_mulSingle (fun _ => f) (fun _ => map_one f) i a j

theorem mapH_mem_U (h : F' ≤ F) {a : (S.above h).H} (ha : a ∈ (S.above h).U) : (S.above h).mapH S h a ∈ S.U := by
  rw [Lev.mem_U] at ha ⊢
  rw [(S.above h).art_mapH_eq_map_art S h rfl, ha, map_one]

theorem near_baseChange (h : F' ≤ F) {x : Pt O (S.Tor N) R} (hx : S.Near x) (hs : (S.above h).IsSeedPt (bc x h).centre) :
    (S.above h).Near (bc x h) := by
  refine ⟨complete_of_le hx.complete (Ideal.FG.map (IsNoetherian.noetherian _) _) (le_trans ?_ Ideal.le_radical), hs⟩
  rw [Lev.eis, Lev.eis, Ideal.map_sup, Ideal.map_sup, Ideal.map_iSup, Ideal.map_iSup, Ideal.map_span, Ideal.map_span,
    Set.image_singleton, Set.image_singleton, map_natCast, map_natCast]
  refine sup_le_sup le_rfl (iSup_mono fun i => ?_)
  rw [Lev.GlobalCharacterIdeal, Lev.GlobalCharacterIdeal, Pt.map_augIdeal, Pt.map_augIdeal]
  refine Ideal.span_mono ?_
  rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  exact ⟨_, ⟨_, mapH_mem_U h ha, rfl⟩, by simp [Lev.toTor, torMap_emb]⟩

theorem pull_baseChange (h : F' ≤ F) (le : S ≤ T) (x : Pt O (T.Tor N) R) :
    (bc x h).pull ((S.above h).toTor (T.above h) N le_rfl) = bc (x.pull (S.toTor T N le_rfl)) h := by
  rw [bc, bc, Pt.pull_pull, Pt.pull_pull]
  refine Pt.pull_congr x fun a => congrArg x.chr (funext fun i => ?_)
  refine ((S.above h).levelNormHom_levelNormHom (T.above h) T le_rfl h ?_ (a i)).trans
    (((S.above h).levelNormHom_levelNormHom S T h le_rfl ?_ (a i)).symm)
  · exact fun w hw => hw.2
  · exact fun w hw => hw.1

theorem unramified_baseChange (h : F' ≤ F) {x : Pt O (T.Tor N) R} (hu : T.Unr S x) : (T.above h).Unr (S.above h) (bc x h) := by
  intro w hw g hg i
  by_cases hD : g ∈ F'.G
  · by_cases k : w ∈ T.above h
    · rw [bc, Pt.chr_pull, Lev.toTor, torMap_emb, (T.above h).levelNormHom_loc T h k hD]
      exact hu w hw g hg i
    · rw [(T.above h).loc_of_not_mem k]; simp
  · rw [(T.above h).loc_of_not_mem_D fun m => hD m.2]; simp

theorem on_baseChange {Th : Theory E O} {ψ : F.G → ZMod p} {x : Pt O (S.Tor (n + 1)) R}
    (P : Th.ComplexesTheorems) (C : Th.Congruence) (h : F.IsStep F' ψ) (hψ : ψ ∈ S.homs (ZMod p)) (hS : S.Large) (hS' : (S.above h.le).Large)
    (hsh : ∀ w ∈ S, Van ψ w ∨ w ∈ pPlaces p ∨ w.IsDeep F.G) (hx : Th.IsPointOfSheet x) (ht : S.IsTransverse (S.ratios x.centre) ψ)
    (hs : (S.above h.le).IsSeedPt (bc x h.le).centre) : Th.IsPointOfSheet (bc x h.le) := by
  obtain ⟨T, le, ψ₁, ξ, hbar, hT⟩ := exists_towerSeed hS.toFull h hψ hsh hx.near.seed ht
  have l0 : IsLayer ψ₁ 0 ψ₁ := ⟨le_rfl, fun g => by simp, fun g => by simp only [pow_zero, one_mul]; rfl⟩
  have hTL : T.Large := (hT.towers.isTowerLayer_above l0).large
  have hdvd (g : F.G) : ψ g = 0 ↔ (p : ℤ_[p]) ∣ ψ₁ g := by
    rw [← hbar]
    exact ⟨Lev.Sd.p_dvd, fun ⟨c, e⟩ => by simp [bar, e]⟩
  have hker (g : F.G) : (g : 𝔾 p) ∈ F'.G ↔ (p : ℤ_[p]) ∣ ψ₁ g := (h.ker g).trans (hdvd g)
  choose ψ' hψ' using fun g : F'.G => (hker (Fld.res h.le g)).1 g.2
  have l : IsLayer ψ₁ 1 ψ' := ⟨h.le, fun g => by rw [pow_one]; exact hker g, fun g => by rw [pow_one]; exact (hψ' g).symm⟩
  obtain ⟨x', hx', hu, hpull, hcentre, -⟩ := exists_raise P hS hTL le.le hx hT.seed
  have hb : Th.IsPointOfSheet (bc x' h.le) := on_baseChange_of_isTowerSeed P C hx' (hcentre ▸ hT) l
  have e : (bc x' h.le).pull ((S.above h.le).toTor (T.above h.le) _ le_rfl) = bc x h.le := by rw [pull_baseChange h.le le.le, hpull]
  have low := levels P (S := S.above h.le) (T := T.above h.le) hS' (hT.towers.isTowerLayer_above l).large le.le (bc x' h.le) hb.near (unramified_baseChange h.le hu)
    (bc x h.le) e.symm (near_baseChange h.le hx.near hs)
  exact (low.on_iff.1 hb).1

end ArtinAllFields.BaseChange₃.JBaseChange
