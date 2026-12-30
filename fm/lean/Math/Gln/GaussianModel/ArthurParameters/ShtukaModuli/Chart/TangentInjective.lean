import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Chart.SectionValues

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier
open Matrix Cartan Word Chevalley Ground
open scoped MatrixGroups LaurentSeries PowerSeries
variable {ι n R T : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground}
  [CommRing R] [Algebra 𝔊.k R] [IsReduced R] [CommRing T] [Algebra 𝔊.k T] {w : List C.Node} {𝔖 : Setup G 𝔊 w}
open Twisted RamanujanBound
open scoped DualNumber

theorem cong_of_map [IsReduced T] {a : R →ₐ[𝔊.k] T} {c} {g h : GL n (𝔊.L R)} (p : (𝔊.disc R).Within c g) (q : (𝔊.disc R).Within c h)
    (e : 𝔊.map a g = 𝔊.map a h) : Cong a c g h := by
  obtain ⟨⟨A, p⟩, B, q⟩ := And.intro (exists_numerator p.1) (exists_numerator q.1)
  refine ⟨A, B, p, q, Matrix.ext fun i j => (𝔊.disc T).injective ?_⟩
  have p := congr(L.map a ($p i j)); have q := congr(L.map a ($q i j))
  simp at p q
  exact p.trans (.trans congr(_ * $e i j) q.symm)

theorem exists_tangent {k σ : Type} [Field k] [Fintype σ] [DecidableEq σ] (v : σ → k) :
    ∃ b : MvPowerSeries σ k →ₐ[k] k[ε], ∀ f, (b f).fst = f.constantCoeff ∧ (b f).snd = ∑ j, v j * f.coeff (.single j 1) :=
  ⟨.ofLinearMap (Algebra.linearMap k k[ε] ∘ₗ MvPowerSeries.coeff 0 + TrivSqZeroExt.inrHom k k ∘ₗ ∑ j, v j • MvPowerSeries.coeff (.single j 1))
    (by simp [MvPowerSeries.coeff_one]) fun f g => by
      ext
      · simp [TrivSqZeroExt.fst_sum]
      · simp [TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum, TrivSqZeroExt.algebraMap_eq_inl, MvPowerSeries.coeff_mul (.single _ 1), Finset.Nat.sum_antidiagonal_succ,
          Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        congr! 1; ring,
    by simp [TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum, TrivSqZeroExt.algebraMap_eq_inl]⟩

namespace Side.Near
variable {S : Side G 𝔊 w} [𝔖.Wide] (E : Embedding 𝔖) (γ : G.points 𝔊.F.K) (x : S.Near R)

theorem exists_bases (π : R →ₐ[𝔊.k] 𝔊.k) (unit : ∀ c, π c ≠ 0 → IsUnit c) : ∃ (b : x.Bases) (l : Gal 𝔊.k) (y : ℕ → R), (∀ j, π (y j) = 0) ∧
    b.l = deformedGallery (l.map (Algebra.ofId 𝔊.k R)) y ∧ b.μ = deformedGallery (teich 𝔊 (l.map (Algebra.ofId 𝔊.k R))) fun j => Δ.teich 𝔊 (y j) := by
  let l := (x.bases.l.map π).map (Algebra.ofId 𝔊.k R : 𝔊.k →+* R)
  obtain ⟨y, z, same⟩ := exists_chain_bend_mem_I_loop (w := w) (π : R →+* 𝔊.k) unit (x.bases.l.map PowerSeries.C) (l.map PowerSeries.C) (one_mem (G.I _)) le_rfl fun j _ => by
    simp [← chamber_eq_chain, map_chamber, show l.map π = x.bases.l.map (π : R →+* 𝔊.k) by ext; simp [l]]
  obtain ⟨u, s⟩ := exists_scaled (G := G) (w := w) (a := S.ch x.m x.p 0) (b := S.ch x.m x.p 0) (m := x.bases.l) (m' := deformedGallery l y) (by
    simpa [chamber_eq_chain, gallery_map_bend, mul_assoc] using same)
  refine ⟨⟨_, _, x.bases.scaled.trans s, _, fun j => ?_⟩, _, y, z, rfl, rfl⟩
  rw [G.chamber_eq_chain]
  refine close_chain (fun j a b => ?_) j
  simp only [Gal.map_apply, deformedGallery, SL2.mul_apply, map_add, map_mul, trunc_teich]; fin_cases b <;> simp [l]

theorem sq (r s : 𝔊.k[ε]) (p : r.fst = 0) (q : s.fst = 0) : r * s = 0 := by ext <;> simp [p, q]

theorem value_deform (a : R →ₐ[𝔊.k] 𝔊.k[ε]) {π : R →ₐ[𝔊.k] 𝔊.k} (hπ : ∀ r, (a r).fst = π r) (J : x.J ≤ RingHom.ker π) (b : x.Bases) {l : Gal 𝔊.k} {y : ℕ → R}
    (zero : ∀ j, π (y j) = 0) (eμ : b.μ = deformedGallery (teich 𝔊 (l.map (Algebra.ofId 𝔊.k R))) fun j => Δ.teich 𝔊 (y j)) {v : MvPowerSeries (Fin w.length) 𝔊.k →ₐ[𝔊.k] 𝔊.k[ε]}
    (hv : ∀ f, (v f).fst = f.constantCoeff ∧ (v f).snd = ∑ j : Fin w.length, (a (y j)).snd * f.coeff (.single j 1)) (s : E.P.Form) :
    a (E.eval (b.family (x.lift 𝔖) γ) s.val) = v (E.eval ((b.family (x.lift 𝔖) γ).at π J).deform s.val) := by
  have const : GeneralLinearGroup.map (Δ.map a) (b.family (x.lift 𝔖) γ).h =
      .map (Δ.map a) (.map (Δ.map ((Algebra.ofId 𝔊.k R).comp π)) (b.family (x.lift 𝔖) γ).h) :=
    have c := (((b.close_chamber₂ le_rfl).inv.mul (x.lift 𝔖).close).mul x.close_back).within.1
    (cong_of_map (a := π) c (within_map ((Algebra.ofId 𝔊.k R).comp π) c) (by rw [Ground.map_map, ← AlgHom.comp_assoc, Subsingleton.elim (π.comp _) (.id ..)]; rfl)).σ
      (by have := 𝔖.four_le; omega) (by have := 𝔖.short le_rfl; have := 𝔖.ramified; omega) (b.incl_h ..) (by rw [incl_map, b.incl_h, Ground.map_σ]) a
      fun r e => (pow_two _).trans (sq _ _ ((hπ r).trans e) ((hπ r).trans e))
  let κ := (Algebra.ofId 𝔊.k 𝔊.k[ε]).comp π
  have base : v.comp ((IsScalarTower.toAlgHom 𝔊.k 𝔊.k _).comp π) = κ := AlgHom.ext fun _ => v.commutes _
  refine (E.isSection s).congr a v (N := RingHom.ker (TrivSqZeroExt.fstHom 𝔊.k 𝔊.k 𝔊.k)) ⟨2, (pow_two _).trans (le_bot_iff.1 (Ideal.mul_le.2 fun r p s => sq r s p))⟩
    (RingHom.ker_isPrime _).isRadical (fun r m => (hπ r).trans (J m)) (fun f => (hv f).1.trans) ?_ (fun j k => ?_) ?_
  · ext i j : 1
    simpa [Path.deform, base, show a.comp ((Algebra.ofId 𝔊.k R).comp π) = κ from AlgHom.ext fun _ => a.commutes _] using congr($const i j)
  · have : v (Path.coordinate 𝔊.k w j) = a (y j) := by
      ext <;> simp [hv, Path.coordinate, k, MvPowerSeries.coeff_index_single_X]; rw [hπ, zero]
    have still {A B : Type} [CommRing A] [Algebra 𝔊.k A] [CommRing B] [Algebra 𝔊.k B] (f : A →ₐ[𝔊.k] B) :
      (l.map (Algebra.ofId 𝔊.k A : 𝔊.k →+* A)).map (f : A →+* B) = l.map (Algebra.ofId 𝔊.k B) := by ext; simp
    change b.μ.map (Δ.map a) j = (deformedGallery ((b.μ.map (Δ.map π)).map (Δ.map (IsScalarTower.toAlgHom ..))) fun j => Δ.teich 𝔊 (Path.coordinate 𝔊.k w j)).map (Δ.map v) j
    simp only [eμ, gallery_map_bend, teich_map, Δ.map_teich, zero, map_zero, gallery_bend_zero]
    simp only [still]; simp only [← teich_map, deformedGallery, this]
    rw [mul_left_inj]; ext c d : 1
    simp only [Gal.map_apply, Δ.map_map, Algebra.comp_ofId]
  · simp only [Path.deform, Family.at_toShtuka, Shtuka.map_frame, Ground.map_map]
    exact congrArg (𝔊.map · _) (AlgHom.ext fun r => Ideal.Quotient.eq.2 (by simp [hπ, TrivSqZeroExt.algebraMap_eq_inl]))

theorem immersion (a : R →ₐ[𝔊.k] 𝔊.k[ε]) (unit : ∀ c, (a c).fst ≠ 0 → IsUnit c) (J : ∀ r ∈ x.J, (a r).fst = 0)
    (h : ∀ s : E.P.Form, (a (E.eval (x.family 𝔖 γ) s.val)).fst = 0 → a (E.eval (x.family 𝔖 γ) s.val) = 0) :
    ∃ (χ : _) (m : Gal 𝔊.k), S.F.tower.Same S.word.length (rescale S.F χ (m.map (Algebra.ofId 𝔊.k 𝔊.k[ε] : 𝔊.k →+* 𝔊.k[ε]))) (x.m.map (a : R →+* 𝔊.k[ε])) := by
  let π := (TrivSqZeroExt.fstHom 𝔊.k 𝔊.k 𝔊.k).comp a
  let κ := (Algebra.ofId 𝔊.k 𝔊.k[ε]).comp π
  obtain ⟨b, l, y, zero, el, eμ⟩ := x.exists_bases π unit
  obtain ⟨v, hv⟩ := exists_tangent fun j : Fin w.length => (a (y j)).snd
  have value := x.value_deform E γ a (π := π) (fun _ => rfl) J b zero eμ hv
  generalize (b.family (x.lift 𝔖) γ).at π _ = z at value
  have still := (E.germ z).immersion (fun j => (a (y j)).snd) fun s e => by
    have value := value s
    rw [x.value_bases γ (E.isSection s) b, map_mul] at value
    rw [Embedding.germ_eval, ← (hv _).1, ← value, TrivSqZeroExt.fst_mul] at e
    rw [Embedding.germ_eval, ← (hv _).2, ← value, h s (((Units.isUnit _).map π).mul_right_eq_zero.1 e), mul_zero]; rfl
  have birkhoff (f : R →+* 𝔊.k[ε]) := x.birkhoff.map f
  simp only [map_chamber, Twist.map_gal] at birkhoff
  refine (S.exists_rescale (birkhoff κ) (birkhoff a) fun j k => ?_).imp fun _ s => ⟨x.m.map π, s⟩
  have eq : GeneralLinearGroup.map (Loop.map (κ : R →+* 𝔊.k[ε])) (S.ch x.m x.p 0 * G.chamber w b.l j) = .map (Loop.map a) (S.ch x.m x.p 0 * G.chamber w b.l j) := by
    rw [map_mul, map_mul, map_chamber, map_chamber]
    refine congrArg₂ _ ?_ (G.chamber_congr fun i p => ⟨rfl, ?_⟩)
    · have this (r) : frob 𝔊 (κ r) = frob 𝔊 (a r) := sub_eq_zero.1 <| (map_sub ..).symm.trans <| (frob_apply _).trans <|
        pow_eq_zero_of_le 𝔊.F₀.one_lt_q ((pow_two _).trans (by apply sq <;> simp [κ, π, TrivSqZeroExt.algebraMap_eq_inl]))
      rw [S.rotation_chamber_zero]; ext c d i : 4; simpa using this _
    · have : a (y i) = 0 := TrivSqZeroExt.ext (zero i) (congrFun still ⟨i, by omega⟩)
      simp only [el, gallery_map_bend]; simp only [deformedGallery]; congr 1
      · ext c d : 1; simp
      · simp [this, κ, zero]
  have m (f : R →+* 𝔊.k[ε]) : _ ∈ G.I _ := (Loop.maps f).mem_group G (b.scaled.mem k)
  simp only [map_mul _ _⁻¹, map_inv, S.map_rotation_chamber] at m
  simpa only [eq, _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] using mul_mem (m κ) (inv_mem (m a))

end Side.Near
end ArthurParameters.Carrier
