import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Transfer.Support
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystem
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.XiElement
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.PositionPart01
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
noncomputable section
namespace ArtinAllFields.EF.MC.Tr
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa PowerSeries Gal
variable {p : ℕ} [Fact p.Prime] {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] {t : Bool}
  {k : PField p} [FiniteDimensional ℚ_[p] k] [HasQuad k]

section
variable {Λ Λ' A A' : Type} [CommRing Λ] [IsCNL Λ] [CommRing Λ'] [IsCNL Λ'] [CommRing A] [IsCNL A] [CommRing A'] [IsCNL A']
  {j : Blk.Unr p →+* Λ} {f : Λ →+* A} {f' : Λ' →+* A'} {r : MatRep k.fixingSubgroup ι Λ} {c c' : σ → Form k.fixingSubgroup ι A} {M M' : Matrix σ σ A}

variable (f r c c' M) in
def Passes : Prop := ∀ i, (c' i).on f r = ∑ l, M i l • (c l).on f r

theorem exists_passes (h : FromEdge j f r) (hp : p ≠ 2) (a : IsPos t j f r c) (b : IsPos t j f r c') : ∃ M, Passes f r c c' M :=
  Classical.axiom_of_choice fun i => (h.isForm_iff hp a).1 (b.form i)

theorem Passes.mul (P : Passes f r c c' M) (z : σ → _) : (Matrix.of fun i l => (c' i).on f r (z l)) = M * Matrix.of fun i l => (c i).on f r (z l) := by
  ext i l; simp [P i, Matrix.mul_apply]

theorem Passes.unique (P : Passes f r c c' M) (Q : Passes f r c c' M') (a : IsCond f r c) : M = M' :=
  let ⟨z, u⟩ := a.indep; ((Matrix.isUnit_iff_isUnit_det _).2 u).mul_right_cancel ((P.mul z).symm.trans (Q.mul z))

theorem Passes.isUnit (P : Passes f r c c' M) (a : IsCond f r c') : IsUnit M.det := by
  obtain ⟨z, u⟩ := a.indep
  rw [P.mul, Matrix.det_mul] at u; exact isUnit_of_mul_isUnit_left u

theorem Passes.map (P : Passes f r c c' M) (h : FromEdge j f r) (hp : p ≠ 2) (a : IsPos t j f r c) (b : IsPos t j f r c') (φ : Λ →+* Λ') [IsLocalHom φ]
    (α : A →+* A') [IsLocalHom α] (e : α.comp f = f'.comp φ) : Passes f' (r.map φ) (fun i => (c i).map α) (fun i => (c' i).map α) (α.mapMatrix M) := by
  obtain ⟨M', Q⟩ := exists_passes (h.map φ α e) hp (a.mapLocal φ α e) (b.mapLocal φ α e)
  have ex (z : contCocycles Λ r.lin ∅) : ∃ y, ∀ c : Form _ ι A, (c.map α).on f' (r.map φ) y = α (c.on f r z) := by
    refine ⟨⟨fun g i => φ (z.1 g i), fun g g' => funext fun i => ?_, .pi fun i => (z.2.cont.map (LinearMap.proj (R := Λ) i)).localHom φ, by simp⟩, fun c => ?_⟩
    · rw [z.2.mul]; exact (φ.map_add _ _).trans (congrArg _ (φ.map_mulVec (r g) (z.1 g') i))
    · have e (x) : α (f x) = f' (φ x) := RingHom.congr_fun e x
      simp [Form.on, Form.val, Form.map, Finsupp.sum_mapRange_index, map_finsuppSum, e]
  choose y hy using ex
  obtain ⟨z, u⟩ := a.indep
  have q := Q.mul fun l => y (z l)
  simp only [hy] at q
  rwa [(((Matrix.isUnit_iff_isUnit_det _).2 u).map α.mapMatrix).mul_right_cancel (a := α.mapMatrix M) (c := M') (by rw [← map_mul, ← P.mul]; exact q)]
end

variable {R G H : Type} [CommRing R] [IsCNL R] [PComplete p R] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] {N : Subgroup G}

instance isCNL_integralIwasawaAlgebra : IsCNL (𝕀 R G) := {}

def ps (A : Type) [CommRing A] (φ : G →ₜ* H) : Iwasawa A G →+* Iwasawa A H := (push A φ).toRingHom
instance {A : Type} [CommRing A] [PComplete p A] (φ : G →ₜ* H) : IsLocalHom (ps A φ) := ⟨(isLocalHom_push φ).1⟩

variable (R) in
theorem ps_inc (φ : G →ₜ* H) : (ps (𝕆 R) φ).comp (inc R G) = (inc R H).comp (ps R⟦X⟧ φ) := RingHom.ext (push_mapCoeff φ _)

theorem universalTwist_apply_eq_of_mul_onePow {Γ : Type} [Group Γ] (ε : Γ →* ℤ_[p]ˣ) (π : Γ →* G) (x : MatRep Γ ι R) (g i l) :
    universalTwist ε π x g i l = Iwasawa.of _ (π g) * algebraMap R⟦X⟧ (𝕀 R G) (onePow R (unitLog₂ (ε g)) * algebraMap R _ (x g i l)) := rfl

theorem map_ps_utw_eq_utw_comp {Γ : Type} [Group Γ] (ε : Γ →* ℤ_[p]ˣ) (π : Γ →* G) (x : MatRep Γ ι R) (φ : G →ₜ* H) :
    (universalTwist ε π x).map (ps _ φ) = universalTwist ε (φ.toMonoidHom.comp π) x := MonoidHom.ext fun g => Matrix.ext fun i l => by
  change push _ φ (universalTwist ε π x g i l) = _
  rw [universalTwist_apply_eq_of_mul_onePow, universalTwist_apply_eq_of_mul_onePow, map_mul, push_of, AlgHom.commutes]; rfl

theorem Passes.supp {j ε π} {x : MatRep k.fixingSubgroup ι R} {r} {c c' : σ → _} {M} (P : Passes (k := k) (inc R G) r c c' M) (e : r = universalTwist (p := p) ε π x)
    (h : FromEdge j (inc R G) r) (hp : p ≠ 2) (a : IsPos t j (inc R G) r c) (b : IsPos t j (inc R G) r c') (m : ∀ g, π g ∈ N)
    (s : ∀ i a, Supp (N : Set G) (c i a)) (s' : ∀ i a, Supp (N : Set G) (c' i a)) : Supp (N : Set G) M.det := supp_of_push fun H _ _ _ φ ψ eq => by
  have Q (φ : G →ₜ* H) := P.map h hp a b _ _ (ps_inc R φ)
  have f {c : σ → Form k.fixingSubgroup ι (𝔸 R G)} (s : ∀ i a, Supp (N : Set G) (c i a)) : (fun i => (c i).map (ps _ φ)) = fun i => (c i).map (ps _ ψ) :=
    funext fun i => Finsupp.ext fun a => push_congr (s i a) eq
  have er : r.map (ps _ φ) = r.map (ps _ ψ) := by rw [e, map_ps_utw_eq_utw_comp, map_ps_utw_eq_utw_comp]; exact congrArg (universalTwist ε · x) (MonoidHom.ext fun g => eq _ (m g))
  have q := Q φ
  rw [f s, f s', er] at q
  change ps _ φ _ = ps _ ψ _
  rw [RingHom.map_det, RingHom.map_det, q.unique (Q ψ) (a.mapLocal _ _ (ps_inc R ψ)).1]

variable {E : ImagQuad p} {B : Base p} {K : Fld E} [B.Over K.G] {j : Blk.Unr p →+* R} {x : MatRep K.G ι R} {T : K.Lev}

theorem isRep_universalTwist_of_small (h : Small T x) (π : T.LevelClassGroup →ₜ* G) : (universalTwist K.ε (π.comp T.toCl).toMonoidHom x).IsRep (𝕀 R G) T.set := by
  have := h.isRep_universalTwist₂.localHom (ps _ π)
  rwa [map_ps_utw_eq_utw_comp] at this

theorem sim_xi (h : Small T x) (π : T.LevelClassGroup →ₜ* G) (hN : localIn (π.comp T.toCl) (pPlaces p) ≤ N) (c : Conds B K ι (𝔸 R G)) (supp : ∀ v i a, Supp N (c v i a))
    (pos : ∀ v, IsPos t ((algebraMap R _).comp j) (inc R G) (cpt (universalTwist K.ε (π.comp T.toCl).toMonoidHom x) v) (c v)) :
    Sim N (push _ π (Xi B t j x T)) (xi (inc R G) (universalTwist K.ε (π.comp T.toCl).toMonoidHom x) T c) := by
  have hp : p ≠ 2 := by have := B.seven_le; omega
  replace hN (w) (m : w ∈ pPlaces p) (g : K.G) (k : ↑g ∈ w.D) : π (T.toCl g) ∈ N := iSup₂_le_iff.1 hN w m ⟨g, k, rfl⟩
  have le : localIn T.toCl (pPlaces p) ≤ N.comap π.toMonoidHom := iSup₂_le fun w m => Subgroup.map_le_iff_le_comap.2 (hN w m)
  obtain ⟨c₀, e, p₀, s₀⟩ : ∃ c : Conds B K ι _, Xi B t j x T = xi (inc R T.LevelClassGroup) (universalTwist K.ε T.toCl.toMonoidHom x) T c ∧
      (∀ v, IsPos t ((algebraMap R _).comp j) (inc R T.LevelClassGroup) (cpt (universalTwist K.ε T.toCl.toMonoidHom x) v) (c v)) ∧ ∀ v i a, Supp (localIn T.toCl (pPlaces p)) (c v i a) :=
    ⟨_, rfl, h.isPos B t j, fun v i a => supp_glob (X := wildLev K) (S := T) T.isLevel.pPlaces_subset (forms B t j v (cpt x v) i a)⟩
  have er : (universalTwist K.ε T.toCl.toMonoidHom x).map (ps _ π) = universalTwist K.ε (π.comp T.toCl).toMonoidHom x := map_ps_utw_eq_utw_comp ..
  have ej : (ps R⟦X⟧ π).comp ((algebraMap R _).comp j) = (algebraMap R _).comp j := RingHom.ext fun a => ((push R⟦X⟧ π).restrictScalars R).commutes (j a)
  have ed (v : B.PrimesAboveP K.K) : FromEdge ((algebraMap R _).comp j) (inc R G) (cpt (universalTwist K.ε (π.comp T.toCl).toMonoidHom x) v) := by
    rw [← er, ← ej]; exact ((h.atEdge B v).fromEdge _).map _ _ (ps_inc R π)
  have p₁ (v) : IsPos t ((algebraMap R _).comp j) (inc R G) (cpt (universalTwist K.ε (π.comp T.toCl).toMonoidHom x) v) (c₀.map (ps _ π) v) := by
    rw [← er, ← ej]; exact (p₀ v).mapLocal _ _ (ps_inc R π)
  choose M P using fun v => exists_passes (ed v) hp (pos v) (p₁ v)
  have s (v) : Supp (N : Set G) (M v).det := (P v).supp (ε := K.ε.comp (B.loc K.K v.emb).toMonoidHom) (x := cpt x v)
    (π := (π.comp T.toCl).toMonoidHom.comp (B.loc K.K v.emb).toMonoidHom) rfl (ed v) hp (pos v) (p₁ v)
    (fun g => hN _ (B.place_mem v.emb) _ (B.mem_D.2 ⟨g, rfl⟩)) (supp v) fun i a => supp_push (s₀ v i a) π le
  obtain ⟨u, hu⟩ := xi_map (B := B) h.isRep_universalTwist₂ h.tame (ps _ π)
  have cy : IsCycles (inc R G) ((universalTwist K.ε T.toCl.toMonoidHom x).map (ps _ π)) (c₀.map (ps _ π)) := by rw [er]; exact fun v => (p₁ v).cycle
  specialize hu _ (inc R G) (c₀.map (ps _ π)) cy
  rw [← ps_inc, ← map_xi, ← e, er, xi_change (isRep_universalTwist_of_small h π) h.tame (fun v => (ed v).regular) M P] at hu
  refine ⟨_, ∏ v, (M v).det, u⁻¹.isUnit, IsUnit.prod_univ_iff.2 fun v => (P v).isUnit (p₁ v).1, supp_of_push fun H _ _ _ φ ψ e => ?_, ?_⟩
  · simp only [map_prod, push_congr (s _) e]
  · rw [mul_assoc, hu, ← mul_assoc, ← map_mul, u.inv_mul, map_one, one_mul]; rfl

end ArtinAllFields.EF.MC.Tr
