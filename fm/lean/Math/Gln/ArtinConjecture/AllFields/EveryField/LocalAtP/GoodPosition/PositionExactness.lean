import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.Cramer
open scoped Matrix TensorProduct
noncomputable section
namespace ArtinAllFields.EF.LocalAtP
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {C S ν ι n n' : Type}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [CommRing S] [Algebra C S]
  [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

variable [Module.Finite C S] [IsLocalRing S] {D : Def K C S ν} {μ : S →ₐ[C] Matrix n n C} {μ' : S →ₐ[C] Matrix n' n' C} {x : n → C}
  {y : Matrix n' n C}

variable [HasQuad K] {t : Bool} {G : Germ K C t} {δ : Kˣ →ₜ* Cˣ} {m : Emb p K → ℤ} (hp : p ≠ 2) (s : Small D.r μ μ' x y)
  (a : IsAlg D.res) (ty : OfType δ m) (h0 : Function.Injective (cob (twist D.res δ)))
include hp s a ty h0

theorem Germ.Good.onto (g : G.Good 0 D δ) : G.Onto (twist (D.on μ) δ) (twist (D.on μ') δ) (prj ν y) := fun z hz => by
  obtain ⟨k, b, c, v, h, li⟩ := g
  have q := s.isShortExactSequence_of_small.twist δ
  obtain ⟨r, ne, f, u, e⟩ := (Cramer.good μ' hp a ty h0 (fun j => ⟨v j, (LinearDevissage.lead_mem (h j).2).2⟩) h li hz).2 rfl
  suffices r • z ∈ (LinearDevissage.sections (twist (D.on μ) δ) G).map (LinearDevissage.appLinearMap₂ K (prj ν y) G.R) from have ⟨z, k⟩ := this; ⟨r, z, ne, k⟩
  rw [← e]
  refine add_mem ?_ (sum_mem fun j _ => Submodule.smul_mem _ _ ?_)
  · obtain ⟨u, rfl⟩ := (LinearDevissage.exact_map q (LinearDevissage.const p C G.R)).2.2 u
    exact ⟨_, LinearDevissage.inPos_cob u, (LinearDevissage.app_eq _).trans (funext (LinearDevissage.cob_mulVec ((LinearDevissage.snd q).rep G) u)).symm⟩
  · obtain ⟨w, hw⟩ := s.surj (Pi.single j.2 1)
    exact ⟨_, ((Cramer.devHom_ten_leftMulMatrix D b μ w).twist δ).inPos (h j.1).1, by rw [LinearDevissage.appLinearMap_apply₂, LinearDevissage.app_app, Cramer.prj_mul_ten b s, hw]⟩

theorem Germ.Good.mid {o} (g : G.Good o D δ) : G.Mid (twist D.res δ) (twist (D.on μ) δ) (inc ν x) := fun z hz u hu e => by
  classical
  obtain ⟨k, b, c, v, h, li⟩ := g
  obtain ⟨f, hf⟩ := (Cramer.good μ hp a ty h0 (fun j => ⟨v j, (LinearDevissage.lead_mem (h j).2).2⟩) h li hz).1
  rw [e, ← (LinearDevissage.fst (s.isShortExactSequence_of_small.twist δ)).cls hu] at hf
  obtain ⟨d, -, hd⟩ := Cramer.step s h0 (by exact Cramer.tens_inj h0 li) hf
  have r (j) := (Cramer.hom_red D b (d j)).twist δ
  exact ⟨o, _, _, (LinearDevissage.sections _ G).sum_mem fun j _ => (r j).inPos (h j).1, LinearDevissage.lead_sum fun j => (r j).lead (h j).2,
    (Pull.cls_sum fun j => (r j).mem (LinearDevissage.lead_mem (h j).2).2).trans hd⟩

end ArtinAllFields.EF.LocalAtP
