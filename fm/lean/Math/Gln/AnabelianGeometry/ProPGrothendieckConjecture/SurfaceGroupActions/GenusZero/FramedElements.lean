import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.FramedElementsOpen
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.Combined

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter
section
variable {p : ℕ} [Fact p.Prime] {Q E : Type} [Group Q] [Group E]
def framedElement (n : ℕ) (_ : E →* MulAut Q) : Type := E × (Fin n → Q)
variable {n : ℕ} {κ : E →* MulAut Q} {χ : E →* ℤ_[p]ˣ}
instance : Mul (framedElement n κ) := ⟨fun a b => (a.1 * b.1, fun c => κ a.1 (b.2 c) * a.2 c)⟩
instance : One (framedElement n κ) := ⟨(1, 1)⟩
instance : Inv (framedElement n κ) := ⟨fun a => (a.1⁻¹, fun c => (κ a.1⁻¹ (a.2 c))⁻¹)⟩
instance : Group (framedElement n κ) := .ofLeftAxioms (fun a b d => Prod.ext (mul_assoc a.1 b.1 d.1) (funext fun c => show κ (a.1 * b.1) _ * (κ _ _ * _) = κ _ (κ _ _ * _) * _ by simp [mul_assoc]))
  (fun a => Prod.ext (one_mul a.1) (funext fun c => show κ 1 _ * 1 = _ by simp)) fun a => Prod.ext (inv_mul_cancel a.1) (funext fun c => mul_inv_cancel (κ a.1⁻¹ (a.2 c)))
variable (κ χ) in
def isTwistedConjugator (v : Multiplicative ℤ_[p] →* Q) (e : E) (t : Q) : Prop := ∀ s, κ e (v (.ofAdd s)) = t * v (.ofAdd (χ e * s)) * t⁻¹
variable {v : Multiplicative ℤ_[p] →* Q} {e e' : E} {t t' : Q}
theorem isTwistedConjugator_mul (a : isTwistedConjugator κ χ v e t) (b : isTwistedConjugator κ χ v e' t') : isTwistedConjugator κ χ v (e * e') (κ e t' * t) := fun s => by
  simp [b s, a _, mul_assoc]
theorem isTwistedConjugator_inv (a : isTwistedConjugator κ χ v e t) : isTwistedConjugator κ χ v e⁻¹ (κ e⁻¹ t)⁻¹ := fun s => (κ e).injective (by simp [a _, mul_assoc])
variable (κ χ) in
def compatibleFramingSubgroup (u : Fin (n + 1) → Multiplicative ℤ_[p] →* Q) : Subgroup (framedElement n κ) where
  carrier := {a | isTwistedConjugator κ χ (u 0) a.1 1 ∧ ∀ c : Fin n, isTwistedConjugator κ χ (u c.succ) a.1 (a.2 c)}
  mul_mem' {x y} a b := ⟨show isTwistedConjugator κ χ _ (x.1 * y.1) 1 by simpa using isTwistedConjugator_mul a.1 b.1, fun c => isTwistedConjugator_mul (a.2 c) (b.2 c)⟩
  one_mem' := ⟨fun s => show κ 1 _ = 1 * u 0 (.ofAdd (χ 1 * s)) * 1⁻¹ by simp, fun c s => show κ 1 _ = 1 * u _ (.ofAdd (χ 1 * s)) * 1⁻¹ by simp⟩
  inv_mem' {x} a := ⟨show isTwistedConjugator κ χ _ (x.1)⁻¹ 1 by simpa using isTwistedConjugator_inv a.1, fun c => isTwistedConjugator_inv (a.2 c)⟩
variable [TopologicalSpace Q] [TopologicalSpace E]
instance : TopologicalSpace (framedElement n κ) := inferInstanceAs (TopologicalSpace (E × (Fin n → Q)))
variable [IsTopologicalGroup Q] (ck : Continuous fun x : E × Q => κ x.1 x.2)
include ck
theorem isTopologicalGroup_framedElement [IsTopologicalGroup E] : IsTopologicalGroup (framedElement n κ) where
  continuous_mul := show Continuous fun x : (E × (Fin n → Q)) × E × (Fin n → Q) => (x.1.1 * x.2.1, fun c => κ x.1.1 (x.2.2 c) * x.1.2 c) from
    .prodMk (by fun_prop) (continuous_pi fun c => .mul (ck.comp (f := fun x : (E × (Fin n → Q)) × E × (Fin n → Q) => (x.1.1, x.2.2 c)) (by fun_prop)) (by fun_prop))
  continuous_inv := show Continuous fun x : E × (Fin n → Q) => (x.1⁻¹, fun c => (κ x.1⁻¹ (x.2 c))⁻¹) from
    .prodMk (by fun_prop) (continuous_pi fun c => .inv (ck.comp (f := fun x : E × (Fin n → Q) => (x.1⁻¹, x.2 c)) (by fun_prop)))
variable [T2Space Q] (cv : Continuous v)
include cv
theorem isTwistedConjugator_of_one (h : κ e (v (.ofAdd 1)) = t * v (.ofAdd (χ e)) * t⁻¹) : isTwistedConjugator κ χ v e t :=
  padicInt_hom_eq_of_eq_at_one (a := (κ e).toMonoidHom.comp v) (b := (MulAut.conj t).toMonoidHom.comp (v.comp (AddMonoidHom.mulLeft (χ e : ℤ_[p])).toMultiplicative)) ((ck.comp (Continuous.prodMk_right e)).comp cv)
    (show Continuous fun s : Multiplicative ℤ_[p] => t * v (.ofAdd (χ e * s.toAdd)) * t⁻¹ by fun_prop) (h.trans (by simp))
theorem isClosed_isTwistedConjugator (cx : Continuous χ) : IsClosed {x : E × Q | isTwistedConjugator κ χ v x.1 x.2} := by
  simp only [isTwistedConjugator, Set.ofPred_forall]
  exact isClosed_iInter fun s => isClosed_eq (ck.comp (f := fun x : E × Q => (x.1, v (.ofAdd s))) (by fun_prop)) (by fun_prop)
end
theorem genusZero_ZF_holds : GenusZeroFramedGroupExists := by
  intro p _ Q E _ _ _ _ _ _ _ _ _ _ n u κ χ mk hP cu ck cx
  obtain ⟨V, _, _, _, _, _, _, z, hV, fz⟩ := exists_isFreeProPOn_sum p n (by have := mk.1; omega)
  have fx := isFreeProPOn_succ_of_onePunctureFrame mk
  obtain ⟨F1, a1, b1⟩ := exists_continuous_family_lift_of_isFreeProPOn fx hV
  obtain ⟨F2, a2, b2⟩ := exists_continuous_family_lift_of_isFreeProPOn fz hP
  obtain ⟨F, a, b⟩ := exists_continuous_family_lift_of_isFreeProPOn fz hV
  obtain ⟨f, cf, hf⟩ : ∃ f : Q →* V, Continuous f ∧ ∀ c : Fin n, f (u c.succ (.ofAdd 1)) = z (.inl c) := ⟨F1 (z ∘ .inl), a1.comp (Continuous.prodMk_right _), b1 _⟩
  have ce : ∀ e, Continuous (κ e) := fun e => ck.comp (Continuous.prodMk_right e)
  have : IsTopologicalGroup (framedElement n κ) := isTopologicalGroup_framedElement ck
  let H := compatibleFramingSubgroup κ χ u
  have : CompactSpace (framedElement n κ) := inferInstanceAs (CompactSpace (E × (Fin n → Q)))
  have : CompactSpace H := isCompact_iff_compactSpace.1 (IsClosed.isCompact (by
    refine IsClosed.inter ((isClosed_isTwistedConjugator ck (cu 0) cx).preimage (f := fun x : E × (Fin n → Q) => (x.1, 1)) (by fun_prop)) (s₂ := {a | ∀ c : Fin n, isTwistedConjugator κ χ (u c.succ) a.1 (a.2 c)}) ?_
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun c => (isClosed_isTwistedConjugator ck (cu c.succ) cx).preimage (f := fun x : E × (Fin n → Q) => (x.1, x.2 c)) (by fun_prop)))
  obtain ⟨k, k1, k2, k3⟩ : ∃ k : E × (Fin n → Q) → V →* V, (Continuous fun x : (E × (Fin n → Q)) × V => k x.1 x.2) ∧ (∀ x y, k x (f y) = f (κ x.1 y)) ∧ ∀ x c, k x (z (.inr c)) = f (x.2 c) * z (.inr c) := by
    let ξ (x : E × (Fin n → Q)) := Sum.elim (fun c : Fin n => f (κ x.1 (u c.succ (.ofAdd 1)))) fun c => f (x.2 c) * z (.inr c)
    refine ⟨fun x => F (ξ x), a.comp (.prodMap (f := ξ) (continuous_pi ?_) continuous_id), fun x =>
      continuous_hom_ext_free_generators₂ hP fx (a := .comp _ f) (b := f.comp (κ x.1).toMonoidHom) ((a.comp (Continuous.prodMk_right _)).comp cf) (cf.comp (ce _)) fun c => (congrArg _ (hf c)).trans (b _ _), fun x c => b _ _⟩
    rintro (c | c)
    · exact cf.comp ((ck.comp (Continuous.prodMk_left _)).comp continuous_fst)
    · exact (cf.comp ((continuous_apply c).comp continuous_snd)).mul continuous_const
  have k0 : ∀ x, Continuous (k x) := fun x => k1.comp (Continuous.prodMk_right x)
  have km : ∀ x y q, k (x.1 * y.1, fun c => κ x.1 (y.2 c) * x.2 c) q = (k x).comp (k y) q := fun x y =>
    continuous_hom_ext_free_generators₂ hV fz (k0 _) ((k0 _).comp (k0 _)) (by rintro (c | c); simp [← hf, k2]; simp [k2, k3, mul_assoc])
  have ke : ∀ x y, κ x.1 = κ y.1 → x.2 = y.2 → ∀ q, k x q = k y q := fun x y s t => continuous_hom_ext_free_generators₂ hV fz (k0 _) (k0 _) (by rintro (c | c); simp [← hf, k2, s]; simp [k3, t])
  let _ : MulDistribMulAction H V :=
    { smul x := k x.1
      one_smul := continuous_hom_ext_free_generators₂ hV fz (a := k (1, 1)) (b := .id V) (k0 _) continuous_id (by rintro (c | c); simp [← hf, k2]; simp [k3])
      mul_smul x y := km x.1 y.1
      smul_mul x := map_mul (k x.1)
      smul_one x := map_one (k x.1) }
  let K := MulDistribMulAction.toMulAut H V
  have cK : Continuous fun x : H × V => K x.1 x.2 := k1.comp (continuous_subtype_val.prodMap continuous_id)
  let μ : H →* E := .mk' (·.1.1) fun _ _ => rfl
  have cm : Continuous μ := continuous_fst.comp continuous_subtype_val
  have ex : ∀ x y : H, κ x.1.1 = κ y.1.1 → x.1.2 = y.1.2 → K x = K y := fun x y s t => MulEquiv.ext (ke x.1 y.1 s t)
  have ab : ∀ x : H, χ (μ x) = 1 → ∀ l : Q →* Multiplicative ℤ_[p], Continuous l → ∀ y, l (κ (μ x) y) = l y := fun x h l c =>
    continuous_hom_ext_free_generators₂ hP fx (a := l.comp (κ (μ x)).toMonoidHom) (c.comp (ce _)) c fun i => (congrArg l (x.2.2 i 1)).trans (by simp [show χ x.1.1 = 1 from h])
  refine ⟨{ Q' := V, E' := H, z := z, f := f, μ := μ, κ' := K, τ := (·.1.2), pro := hV, fr := fz, con := ⟨cf, cm, cK⟩
            ret := ⟨F2 (Sum.elim (fun c => u c.succ (.ofAdd 1)) 1), a2.comp (Continuous.prodMk_right _),
              continuous_hom_ext_free_generators₂ hP fx (a := .comp _ f) (b := .id Q) ((a2.comp (Continuous.prodMk_right _)).comp cf) continuous_id fun c => (congrArg _ (hf c)).trans (b2 _ _)⟩
            gen := hf
            act := fun x => ⟨fun y => (k2 x.1 y).symm, fun s => (x.2.1 s).trans (by simp; rfl), fun c => ⟨k3 x.1 c, x.2.2 c⟩⟩
            sur := fun e t r s => ⟨⟨(e, t), isTwistedConjugator_of_one ck (cu 0) (by simpa using r), fun c => isTwistedConjugator_of_one ck (cu _) (s c)⟩, rfl, rfl⟩
            ext := ex, cen := ?_, opn := isOpen_trivialModPSubgroup₂ hV fz cK, pow := fun x h => ?_ }⟩
  · rintro ⟨⟨e, t⟩, r, s⟩ q (h : κ e = _)
    obtain ⟨-, -, g1, -, g2, -⟩ := MarkedLine.markedLine_G1 p Q _ _ mk (A.index_eq_prime_pow_of_proP hP)
    have x1 : χ e = 1 := Units.ext (g1 (κ e) _ _ ⟨ce e, Fin.cons 1 t, Fin.cases ⟨u 0, cu 0, rfl, by simp [r 1]⟩ fun c => ⟨u _, cu _, rfl, by simp [s c 1, mul_assoc]⟩⟩ (h ▸ g2 q))
    have cz : ∀ i w, isTwistedConjugator κ χ (u i) e w → ∃ m, w = q * u i (.ofAdd m) := fun i w o => by
      obtain ⟨m, d, d1, d2, d3⟩ := (MarkedLine.cz_holds₂ p Q _ _ mk (A.index_eq_prime_pow_of_proP hP)).1 i 1 _ (q⁻¹ * w) one_ne_zero ⟨u i, cu i, rfl, rfl⟩ (by
        have := o 1
        simp only [h, x1, MulAut.conj_apply, Units.val_one, one_mul] at this
        rw [mul_assoc, mul_inv_eq_iff_eq_mul.1 this.symm]; group)
      exact ⟨m, by rw [← padicInt_hom_eq_of_eq_at_one d1 (cu i) d2, d3]; simp⟩
    refine ⟨x1, ?_⟩
    rintro ⟨⟨e', t'⟩, r', s'⟩ (h' : χ e' = 1)
    obtain ⟨m, d⟩ := cz _ _ r
    have d : κ e' q = q := by rw [eq_inv_of_mul_eq_one_left d.symm]; simp [r' m, h']
    refine (map_mul K _ _).symm.trans (.trans (ex _ _ (show κ (e * e') = κ (e' * e) from MulEquiv.ext fun y => by simp [h, d]) (funext fun c => show κ e (t' c) * t c = κ e' (t c) * t' c from ?_)) (map_mul K _ _))
    obtain ⟨m, o⟩ := cz _ (t c) (s c)
    simp [o, h, d, s' c m, h', mul_assoc]
  · have pw : ∀ l : Q →* Multiplicative ℤ_[p], Continuous l → ∀ c (m : ℕ), l ((x ^ m).1.2 c) = l (x.1.2 c) ^ m := fun l o c m => by
      induction m with
      | zero => rw [pow_zero, pow_zero]; exact map_one l
      | succ m i => rw [pow_succ', pow_succ, ← i, ← ab x h l o ((x ^ m).1.2 c), ← map_mul]; rfl
    refine ⟨mem_trivialModPSubgroup_of_prime_dvd hV fz cK fun l o => ?_, fun l o c => pw l o c p⟩
    rintro (c | c)
    · rw [← hf, show K (x ^ p) (f _) = f (κ (μ (x ^ p)) _) from k2 _ _, map_div, show l (f (κ _ _)) = _ from ab (x ^ p) (by simp [h]) (l.comp f) (o.comp cf) _]; simp
    · rw [show K (x ^ p) _ = _ from k3 _ c, mul_div_cancel_right, show l (f _) = _ from pw (l.comp f) (o.comp cf) c p]; simp
end ProPGrothendieck.SurfaceGroupOuterActions.K
