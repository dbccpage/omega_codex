import Gln.GaussianModel.ArthurParameters.TraceBound.Annihilation
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Chart.Main
import Gln.GaussianModel.ArthurParameters.Chow.FormalChart

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Bound
open Cartan Word Chevalley Ground RamanujanBound Chow Trace _root_.ArthurParameters.Carrier
open scoped MatrixGroups LaurentSeries
variable {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground} {w : List C.Node}
  {𝔖 : Setup G 𝔊 w} {E : Embedding 𝔖} (M : E.Moduli) (S : Side G 𝔊 w) {H : Type} [AddCommGroup H] [Module ℂ H] (ρ : Representation ℂ 𝔖.Γ H)

variable {S} in
theorem lies_of_lies {γ m} {z : Path 𝔊.k 𝔖} (h : S.Lies γ m z) : Lies S (fun j => 𝔊.const 𝔊.k γ.1 • mix j (Trace.pt G S.word (S.F.gal m))) z := fun j l => by
  have := 𝔖.roomy
  have := length_side S
  obtain ⟨g, c, mem⟩ := h.close j l
  dsimp only
  split_ifs with le <;> rw [mix_pt (𝔖.lt (by omega)) (by omega)]
  · refine congrArg _ (QuotientGroup.eq.2 ?_).symm
    simpa [mul_assoc] using (((close_chamber (w := S.word) (S.F.gal m) (S.back.length + j)).inv.mul c).mem_iff (mul_add G.stride .. ▸ 𝔖.lt (by omega))).2
      (by simpa [Side.ch, le] using mem)
  obtain ⟨i, e⟩ : ∃ i, S.back.length + j = S.word.length + i := Nat.exists_eq_add_of_le (by omega)
  have last (i) : G.chamber S.word (S.F.gal m) (S.word.length + i) = G.last S.word (S.F.gal m) := by
    induction i with
    | zero => rfl
    | succ i h => simp [← add_assoc, Chevalley.chamber, h, Chevalley.step]
  obtain ⟨len, q⟩ := S.twist.resolve_left fun h => by simp [h.1] at this; omega
  replace mem : (G.chamber S.word m (j - S.front.length))⁻¹ * g ∈ G.I (loop _) := by simpa [Side.ch, e, last, mul_assoc] using mul_mem h.core mem
  refine (QuotientGroup.eq.2 ?_).symm
  simpa [mul_assoc] using (((close_chamber (w := S.word) (S.F.gal m) (j - S.front.length)).inv.mul c.σ).mem_iff (mul_add G.stride .. ▸ 𝔖.lt (by omega))).2 (by
    rw [G.chamber_congr (m := S.F.gal m) (m' := m.map (frob 𝔊)) fun i _ => ⟨rfl, by ext; simp [Twist.gal, show i < S.F.len by omega, q]⟩, ← map_chamber, ← map_inv, ← map_mul]
    exact (Loop.maps _).mem_group G mem)

variable [𝔖.Wide] (t : M.X.G →+ ℤ)

def cycle (f : 𝔖.Site → H) : Chow.Cycle S.F.cone.B →ₗ[ℂ] M.cover.Test ρ := ∑ c, (place M ρ c.γ).flip (f c) ∘ₗ push (M.chart S c.γ t).pt

theorem cycle_apply (f x) : cycle M S ρ t f x = ∑ c, test M.cover ρ (fun y => ρ (M.sheetAt c.γ y) (f c)) (push (M.chart S c.γ t).pt x) := by simp [cycle, place_apply]

theorem core_dom (γ f) : (M.chart S γ t).core ⊆ M.cover.dom ρ fun y => ρ (M.sheetAt γ y) f := fun y m => ⟨M.core_subset m, fun z l => by
  simp [← M.move_sheetAt (M.exists_touches ⟨M.core_subset m, subset_lowerClosure m⟩).choose_spec l]⟩

variable {M S ρ t} {x : Chow.Cycle S.F.cone.B}

theorem chern_cycle {L g} (e : ∀ γ, (M.chart S γ t).deg L = g) (o : x ∈ on (S.F.cone.B.zeros S.F.cone.core)) (f) :
    Variety.Test.chern L (cycle M S ρ t f x) = cycle M S ρ t f (chern g x) := by
  have : M.cover.Smooth := ⟨M.cover_I ▸ M.smooth⟩
  rw [cycle_apply, cycle_apply, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have dom := core_dom M S ρ t c.γ (f c)
  rw [← e c.γ, test_rat ((push_chart_chern _ L o).mono (rat_mono dom)), test_chern ((isMap_chart _).push_on (fun y m => dom ⟨y, m, rfl⟩) o)]

theorem chern_pow_cycle {N d g j} {v : Satake.Sub S.word → Satake.Frac ι} (l : N ≤ 𝔖.radius / 4) {f : equivariant (base 𝔊) (inclusion 𝔖) ρ}
    (K : ∀ (F M : Type) [AddCommGroup F] [Module ℂ F] [AddCommGroup M] [Module ℂ M] (T : Satake.Trace F M 𝔊.q N S.word) (f),
      Satake.IsForm 𝔊.q g T.B f → T.tr [] d (.of fun y _ => bundle y.2 S.F.lam ^ j * v y.2) f = 0) (form : Satake.IsForm 𝔊.q g (hop ·) f.1)
    {L} {a : ℕ} (pos : 0 < a) (e : ∀ γ, (M.chart S γ t).deg L = a • S.F.cone.lam) (o : x ∈ on (S.F.cone.B.zeros S.F.cone.core))
    (h : HasClass (push (Y := S.F.cone.B) S.F.map.pt x) v) : (Variety.Test.chern L ^ j : Module.End ℂ _) (cycle M S ρ t (f.1 ·.γ) x) = 0 := by
  let π : Mor S.F.cone.B (G.B S.word 𝔊.k) := @Mor.of _ _ _ _ S.F.cone.B _ _ S.F.map (inferInstanceAs S.F.map.Linear)
  have up : IsUpperSet (S.F.cone.B.zeros S.F.cone.core) := fun _ _ l m => Variety.mem_zeros_of_le m l
  obtain ⟨y, o, h, e⟩ : ∃ y ∈ on (S.F.cone.B.zeros S.F.cone.core), HasClass (push π y) (fun ε => bundle ε S.F.lam ^ j * v ε) ∧
      (Variety.Test.chern L ^ j : Module.End ℂ _) (cycle M S ρ t (f.1 ·.γ) x) = (a : ℂ) ^ j • cycle M S ρ t (f.1 ·.γ) y := by
    clear K
    induction j with
    | zero => exact ⟨x, o, by simpa using! h, by simp⟩
    | succ j ih =>
      obtain ⟨y, o, h, q⟩ := ih
      refine ⟨(a : ℂ)⁻¹ • chern (a • S.F.cone.lam) y, Submodule.smul_mem _ _ (Finsupp.supported_mono Set.inter_subset_left
        ((isMap_id up).gysin_on (Set.mapsTo_univ ..) o)), (Localises.mul (g := S.F.lam) h fun P => ?_).congr fun _ => by congr! 2; ring!, ?_⟩
      · rw [π.degree_push, π.degree_push, map_smul, LinearMap.smul_apply, degree_chern, map_nsmul, smul_mul_assoc, map_nsmul, map_mul (Chow.Sym.map _), Sym.map_c₁,
          show π.deg S.F.lam = S.F.cone.lam from S.F.smul_lam.symm]
        simp [pos.ne']
      rw [pow_succ', Module.End.mul_apply, q, map_smul, chern_cycle e o]
      simp [pow_succ, mul_smul, pos.ne']
  have point (y) (c : IsMax y) (m : y ∈ S.F.cone.B.zeros S.F.cone.core) : ∃ m : Gal 𝔊.k, (S.F.model.coords m).pt = y ∧ π y = Trace.pt G _ (S.F.gal m) ∧
      G.last S.word (S.F.gal m) ∈ G.I (loop _) := by
    obtain ⟨v, rfl⟩ := Variety.Point.exists_coords c
    obtain ⟨l, rfl⟩ := S.F.model.coords_surjective v
    exact ⟨l, rfl, S.F.map_pt l, S.F.mem_core.1 m⟩
  rw [e]
  refine smul_eq_zero_of_right _ (.trans (by simp [cycle]) (kills M S ρ (v := fun ε => bundle ε S.F.lam ^ j * v ε) l K form (p := (· ∈ S.F.cone.B.zeros S.F.cone.core)) π (fun y c m => ?_)
    (fun c => (isMap_chart (M.chart S c.γ t)).mono (upper_hull _) fun y m => by_contra fun no => ?_) (fun γ y c m => ?_) (fun y m _ l _ => up l (o m)) h))
  · obtain ⟨m, -, e, h⟩ := point y c m
    rw [e, chamber_point le_rfl]; exact QuotientGroup.eq.2 (by simpa)
  · obtain ⟨z, l, c, no⟩ := Variety.Point.exists_isMax_mem (Variety.isClosed_zeros _).isOpen_compl no
    exact no (m z l c)
  obtain ⟨m, rfl, e, h⟩ := point y c m
  exact ⟨_, M.chart_pt t ((S.point h).lies 𝔖 γ.γ), e ▸ lies_of_lies ((S.point h).lies 𝔖 γ.γ)⟩

end ArthurParameters.Bound
