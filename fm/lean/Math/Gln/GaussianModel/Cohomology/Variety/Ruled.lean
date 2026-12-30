import Gln.GaussianModel.Cohomology.Variety.DoubleCover
import Gln.GaussianModel.Cohomology.Variety.Smooth

noncomputable section
namespace RamanujanBound.Variety

variable {k k' : Type} [CommRing k] [CommRing k'] (X : Variety k) {Y : Variety k'} (h : X.G)

abbrev ruledCone : Variety k := (X.regrade (.inl X.G ℤ)).poly (![(0, 1), (h, 1)] : Fin 2 → X.G × ℤ)

@[instance_reducible] def ruled : Variety k where
  G := X.G × ℤ
  A := MvPolynomial (Fin 2) X.A
  deg := (X.ruledCone h).deg
  graded := (X.ruledCone h).graded
  irr := X.irr.map MvPolynomial.C * Ideal.span (.range MvPolynomial.X)
  irr_fg := (X.irr_fg.map _).mul (Submodule.fg_span (Set.toFinite _))
  irr_homog := (X.ruledCone h).irr_homog.mul
    ((X.ruledCone h).homog_span (Set.forall_mem_range.2 fun i => ⟨_, ((X.regrade (.inl X.G ℤ)).polyVar _ i).mem⟩)).out

namespace Ruled

@[simps deg] def proj : Map (X.ruled h) X :=
  ⟨MvPolynomial.C (σ := Fin 2) (R := X.A), .inl X.G ℤ, fun m => ((X.regrade (.inl X.G ℤ)).polyMap (![(0, 1), (h, 1)] : Fin 2 → X.G × ℤ)).map_mem (X.mem_regrade _ m),
    Ideal.mul_le_inf.trans (inf_le_left.trans Ideal.le_radical)⟩

instance : (proj X h).Linear := ⟨fun _ => rfl⟩

theorem var_mem (i : Fin 2) : (.X i : MvPolynomial (Fin 2) X.A) ∈ (X.ruled h).deg ((![(0, 1), (h, 1)] : Fin 2 → X.G × ℤ) i) :=
  ((X.regrade (.inl X.G ℤ)).polyVar (![(0, 1), (h, 1)] : Fin 2 → X.G × ℤ) i).mem

@[simps deg] def u : (X.ruled h).Form := ⟨((0, 1) : X.G × ℤ), (.X 0 : MvPolynomial (Fin 2) X.A), var_mem X h 0⟩

@[simps deg] def v : (X.ruled h).Form := ⟨((h, 1) : X.G × ℤ), (.X 1 : MvPolynomial (Fin 2) X.A), var_mem X h 1⟩

theorem relProj : (proj X h).RelProj (.snd X.G ℤ) ![u X h, v X h] := by
  have e : (fun i => (![u X h, v X h] i).val) = MvPolynomial.X := by ext1 i; fin_cases i <;> rfl
  refine ⟨Prod.mk_left_injective _, fun (g : X.G × ℤ) => ⟨fun e => ⟨g.1, Prod.ext rfl e.symm⟩, fun ⟨_, e⟩ => e ▸ rfl⟩, fun n => ⟨((0, n) : X.G × ℤ), rfl⟩,
    fun i => by fin_cases i <;> rfl, ?_, by rw [e]; rfl⟩
  rw [e]
  exact .of_surjective _ fun p => ⟨p, MvPolynomial.eval₂_eta p⟩

instance [X.Projective] : (X.ruled h).Projective := (relProj X h).projective

instance [X.Projective] [X.IsSmooth] : (X.ruled h).IsSmooth := (isSmooth_iff _).2 fun y =>
  @isSmoothAt_of_under k _ X.A (MvPolynomial (Fin 2) X.A) _ _ _ _ _ _ _ y.ideal y.isPrime (IsSmooth.out.isSmoothAt_comap (proj X h) (y := y) (by simp))

theorem flat_proj : (proj X h).ring.Flat := (RingHom.flat_algebraMap_iff (R := X.A) (S := MvPolynomial (Fin 2) X.A)).2 inferInstance

theorem irr_eq : (X.ruled h).irr = X.irr.map (proj X h).ring * Ideal.span {(u X h).val, (v X h).val} :=
  congrArg (X.irr.map MvPolynomial.C * Ideal.span ·) (show Set.range (MvPolynomial.X (R := X.A) (σ := Fin 2)) = {.X 0, .X 1} by
    ext; simp [Fin.exists_fin_two, eq_comm])

variable {X h} (φ : Map Y X) (l : Y.G) (a b : Y.A) (ha : a ∈ Y.deg l) (hb : b ∈ Y.deg (φ.deg h + l)) (irr : Y.irr ≤ (Ideal.span {a, b}).radical)

def lift : Map Y (X.ruled h) where
  ring := MvPolynomial.eval₂Hom (σ := Fin 2) φ.ring ![a, b]
  deg := φ.deg.coprod (zmultiplesHom _ l)
  map_mem {g p} m := Map.eval_mem (X := X.regrade (.inl X.G ℤ)) (![(0, 1), (h, 1)] : Fin 2 → X.G × ℤ)
    (φ.toRegrade (.inl X.G ℤ) (φ.deg.coprod (zmultiplesHom _ l)) fun g => (congrArg (φ.deg g + ·) (zero_zsmul l)).trans (add_zero _)) (v := ![a, b]) (g := g) (p := p)
    (Fin.forall_fin_two.2 ⟨show a ∈ Y.deg (φ.deg 0 + (1 : ℤ) • l) by simpa, show b ∈ Y.deg (φ.deg h + (1 : ℤ) • l) by simpa⟩) m
  irr_le := by
    change _ ≤ (Ideal.map (MvPolynomial.eval₂Hom φ.ring ![a, b]) (X.irr.map MvPolynomial.C * Ideal.span (.range MvPolynomial.X))).radical
    rw [Ideal.map_mul, Ideal.radical_mul, Ideal.map_map, MvPolynomial.eval₂Hom_comp_C, Ideal.map_span, ← Set.range_comp]
    exact le_inf φ.irr_le (irr.trans (Ideal.radical_mono (Ideal.span_mono (Set.pair_subset ⟨0, by simp⟩ ⟨1, by simp⟩))))

@[simp] theorem lift_deg (g : X.G) (n : ℤ) : (lift φ l a b ha hb irr).deg ((g, n) : X.G × ℤ) = φ.deg g + n • l := rfl
@[simp] theorem lift_proj (x : X.A) : (lift φ l a b ha hb irr).ring ((proj X h).ring x) = φ.ring x := MvPolynomial.eval₂Hom_C ..
@[simp] theorem lift_u : (lift φ l a b ha hb irr).ring (u X h).val = a := MvPolynomial.eval₂Hom_X' ..
@[simp] theorem lift_v : (lift φ l a b ha hb irr).ring (v X h).val = b := MvPolynomial.eval₂Hom_X' ..

@[simp] theorem proj_comp_lift : (proj X h).comp (lift φ l a b ha hb irr) = φ :=
  Map.ext (RingHom.ext (lift_proj φ l a b ha hb irr)) (AddMonoidHom.ext fun g => show φ.deg g + (0 : ℤ) • l = _ by simp)

instance [Algebra k k'] [c : φ.Linear] : (lift φ l a b ha hb irr).Linear := ⟨fun x => (lift_proj φ l a b ha hb irr _).trans (c.commutes x)⟩

theorem map_ext {φ ψ : Map Y (X.ruled h)} (p : (proj X h).comp φ = (proj X h).comp ψ) (d : φ.deg (u X h).deg = ψ.deg (u X h).deg)
    (a : φ.ring (u X h).val = ψ.ring (u X h).val) (b : φ.ring (v X h).val = ψ.ring (v X h).val) : φ = ψ := by
  refine Map.ext (MvPolynomial.ringHom_ext (fun x => congr(($p).ring x)) (Fin.forall_fin_two.2 ⟨a, b⟩)) (AddMonoidHom.ext fun g => ?_)
  rw [show g = (proj X h).deg g.1 + g.2 • (u X h).deg from Prod.ext (show g.1 = g.1 + g.2 • 0 by simp) (show g.2 = 0 + g.2 • 1 by simp)]
  rw [map_add, map_add, map_zsmul, map_zsmul, d]
  exact congr(($p).deg g.1 + _)

variable {f : X.A} (hf : f ∈ X.deg h)

theorem mul_u_mem (hf : f ∈ X.deg h) : (proj X h).ring f * (u X h).val ∈ (X.ruled h).deg ((proj X h).deg h + (u X h).deg) :=
  (X.ruled h).mul_mem ((proj X h).map_mem hf) (u X h).mem rfl

variable (X h) in
theorem v_mem : (v X h).val ∈ (X.ruled h).deg ((proj X h).deg h + (u X h).deg) := by
  convert (v X h).mem using 2
  exact Prod.ext (add_zero h) (zero_add 1)

abbrev inv : Map (X.ruled h) (X.ruled h) :=
  lift (proj X h) _ (u X h).val ((proj X h).ring f * (u X h).val - (v X h).val) (u X h).mem (sub_mem (mul_u_mem hf) (v_mem X h)) <|
    (irr_eq X h).trans_le <| Ideal.mul_le_inf.trans <| inf_le_right.trans <| le_trans (Ideal.span_le.2 <| Set.pair_subset
      (Ideal.subset_span (by simp)) (Ideal.mem_span_pair.2 ⟨(proj X h).ring f, -1, by ring⟩)) Ideal.le_radical

theorem inv_deg (g : (X.ruled h).G) : (inv hf).deg g = g := show ((g.1, 0) + g.2 • (0, 1) : X.G × ℤ) = (g : X.G × ℤ) by simp

@[simp] theorem inv_comp_inv : (inv hf).comp (inv hf) = .id _ :=
  map_ext (Map.ext (RingHom.ext fun _ => by simp) (AddMonoidHom.ext fun _ => (inv_deg hf _).trans (inv_deg hf _))) ((inv_deg hf _).trans (inv_deg hf _)) (by simp) (by simp)

end Ruled

namespace Double

variable {X h} (D : X.Double h)

abbrev toRuled : Map D.cover (X.ruled h) :=
  Ruled.lift D.proj 0 1 D.w D.cover.one_mem (by rw [add_zero]; exact D.w_mem) fun x _ => Ideal.le_radical (Ideal.mem_span_pair.2 ⟨x, 0, by simp⟩)

theorem toRuled_comp_inv : D.toRuled.comp D.inv = (Ruled.inv D.f_mem).comp D.toRuled :=
  Ruled.map_ext (Map.ext (RingHom.ext fun _ => by simp) (AddMonoidHom.ext fun _ => congrArg D.toRuled.deg (Ruled.inv_deg D.f_mem _).symm))
    (congrArg D.toRuled.deg (Ruled.inv_deg D.f_mem _).symm) (by simp) (by simp)

end Double
end RamanujanBound.Variety
