import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.EndColumn.GroupRingLemmaKey
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.EndColumn.IdealCocycles
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.RegularPoints.Flow
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.RegularPoints.Square
noncomputable section
namespace ArtinAllFields.EF.Rat.LinkedModules.EndColumn
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Module Sh.RegularPoints
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {A : D.Cls} {n c₀ n₀ : ℕ} {S T : D.K.Lev} {O B k : Type} [CommRing O] [IsScal p O] [CommRing B] {P : Sol D.K n B}
open Gal.Det
variable [IsCNL B] [Field k] [CharP k p] [Algebra B k] (le : c₀ + n₀ ≤ n) {i l : Fin (n + 1)} {X : D.K.G →* MatrixVectorAlgebra n k} {Q : GPt D.K n k}

theorem exists_indep (cx : IsCont B X) (unr : ∀ g ∈ inertiaOff D.K.G S.set, X g = 1)
    (ind : ∀ v : D.K.Prime, v.place ∈ A.set → Pairwise fun a b : Fin (n + 1) → ℕ => ∃ g ∈ Dec v, ∏ j, ch j (X g) ^ a j ≠ ∏ j, ch j (X g) ^ b j) :
    ∃ g : D.K.ε.ker, Function.Injective fun a : Fin (n + 1) → ℕ => ∏ j, ch j (X g) ^ a j := by
  obtain ⟨v, m, out, -⟩ := RankInduction₂.far_frob (A := A) S isOpen_univ (by simp) (by simp) ⟨1, trivial, map_one _⟩
  have d := deep_of_mem m
  refine ⟨⟨frob v, d.2 ⟨frob_mem v, (frob v).2⟩⟩, fun a b e => (ind v m).eq fun ⟨g, hg, ne⟩ => ?_⟩
  obtain ⟨F, hF⟩ : ∃ F : (Fin (n + 1) → ℕ) → D.K.G →* k, ∀ a g, ∏ j, ch j (X g) ^ a j = F a g :=
    ⟨fun a => ∏ j, ((ch j).toMonoidHom.comp X) ^ a j, by simp⟩
  have c (a) : IsCont B (F a) := (IsCont.prod .univ fun j _ => ((isCont_iff_components.1 cx).1 j j).pow (a j)).congr (hF a)
  have cl := ((c a).sub (c b)).isClosed_zero
  simp only [hF, sub_eq_zero] at e ne cl
  obtain ⟨x, h, e⟩ := d.marked.toIsOver.D_le (K := D.K.K) (H := ((F a).eqLocus (F b)).map D.K.G.subtype) (D.K.K.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ cl)
    ⟨tau v, show F a _ = F b _ by simp [← hF, unr _ (tau_unr out)], rfl⟩ ⟨frob v, e, rfl⟩ ⟨hg, g.2⟩
  cases Subtype.ext e
  exact ne h

variable (X i l) in
def Alien (θ : D.K.G → k) : Prop := ∀ (d : D.K.G → MatrixVectorAlgebra n k →ₗ[k] k) (t : k), (∀ g h b, cut le b = 0 → d (g * h) b = d g (X h * b) + d h (b * X g)) →
  (∀ (g : D.K.ε.ker) b, cut le b = 0 → b.y = 0 → d g b = 0) → (∀ g : D.K.ε.ker, d g (pp l (X g)) + t * (om i l (X g) * θ g) = 0) → t = 0

theorem alien (en : IsEnd c₀ n₀ l) (ne : i ≠ l) (hQ : IsMul Q) (ht : Q.t = 0) (sp : Q.Spans) (eQ : ∀ g, (Q.x g).y = (X g).y)
    (ind : ∃ g : D.K.ε.ker, Function.Injective fun a : Fin (n + 1) → ℕ => ∏ j, ch j (X g) ^ a j) {β γ e} (hβ : GaloisPointDerivations.Coc Q i l β) (hγ : GaloisPointDerivations.Coc Q l i γ)
    (he : ∀ g h, (e : D.K.G → k) (g * h) = e g + e h + γ g⁻¹ * β h) (nβ : β ∉ GaloisPointDerivations.own Q i l) (nγ : γ ∉ GaloisPointDerivations.own Q l i) : Alien le i l X (GaloisPointDerivations.th Q i l β γ e) := fun d t mul z F => by
  obtain ⟨φ, ind⟩ := ind
  obtain ⟨x, hx⟩ : ∃ x : MonoidAlgebra k D.K.ε.ker →ₐ[k] MatrixVectorAlgebra n k, ∀ g c, x (.single g c) = c • X g := ⟨MonoidAlgebra.lift _ _ _ (X.comp D.K.ε.ker.subtype), by simp⟩
  have pr (u) : (x u).y = GaloisPointDerivations.pr Q u := by
    induction u using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ a b => simp [a, b]
    | single => simp [hx, GaloisPointDerivations.pr, eQ]
  have ext (G : MonoidAlgebra k D.K.ε.ker →ₗ[k] k) (h : ∀ g, G (.single g 1) = 0) (u) : G u = 0 :=
    u.induction_on (motive := (G · = 0)) h (by simp +contextual) (by simp +contextual)
  obtain ⟨b, b0, hb⟩ := not_forall₂.1 (mt (hβ.mem_own_of_spans hQ ht sp ne) nβ)
  obtain ⟨a, a0, ha⟩ := not_forall₂.1 (mt (hγ.mem_own_of_spans hQ ht sp ne.symm) nγ)
  refine (mul_eq_zero_iff_right ha).1 <| (mul_eq_zero_iff_right hb).1 <| key p D.K.odd (h := le) x (φ := .single φ 1) (by simpa only [hx, one_smul] using ind) en ne (GaloisPointDerivations.lin d)
    (t • GaloisPointDerivations.lin (GaloisPointDerivations.th Q i l β γ e)) (GaloisPointDerivations.lin (GaloisPointDerivations.ent Q l β)) (t • GaloisPointDerivations.lin (GaloisPointDerivations.ent Q i γ)) (fun u v b h => ?_) (fun u b h y => ext ((GaloisPointDerivations.lin d).flip b) (fun g => by simp [z g b h y]) u)
    (by simp only [pr]; exact hβ.der₀ hQ ht) (fun u v => by simp only [pr, LinearMap.smul_apply, smul_eq_mul, hγ.der₀ hQ ht u v]; ring) (fun u v hu hv => ?_)
    (Γ := MonoidHom.mrange (MonoidAlgebra.of k _)) (fun G h => ext G fun g => h _ ⟨g, rfl⟩) (fun _ ⟨g, e⟩ => e ▸ (Group.isUnit g).map _) ⟨φ, rfl⟩ ?_ ((pr a).trans a0) ((pr b).trans b0)
  · induction u using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ a b => simp [add_mul, mul_add, a, b]; ring
    | single => induction v using MonoidAlgebra.induction_linear with
      | zero => simp
      | add _ _ a b => simp only [add_mul, mul_add, map_add, LinearMap.add_apply, a, b]; ring
      | single => simp [hx, mul _ _ b h]; ring
  · obtain ⟨f, f', q⟩ := GaloisPointDerivations.th_mul₀ hQ ht hβ hγ he
    rw [pr] at hu hv
    rw [LinearMap.smul_apply, GaloisPointDerivations.lin_sep _ ![GaloisPointDerivations.ent Q i γ, GaloisPointDerivations.ent Q l β, Q.χ i, f, Q.χ l, f'] ![GaloisPointDerivations.ent Q l β, GaloisPointDerivations.ent Q i γ, f, Q.χ i, f', Q.χ l] fun _ _ => by rw [Fin.sum_univ_six]; exact q ..]
    simp [Fin.sum_univ_six, GaloisPointDerivations.lin_χ, hu, hv]; ring
  · rintro _ ⟨g, rfl⟩
    simpa [hx, mul_left_comm] using F g

theorem far_ideal (en : IsEnd c₀ n₀ l) (ne : i ≠ l) (cx : IsCont B X) (unr : ∀ g ∈ inertiaOff D.K.G S.set, X g = 1) (pX : ProP S X) {θ} (hθ : IsCls S B θ) (pθ : ProP S θ)
    (no : Alien le i l X θ) : ∀ᶠ T in far A, S ≤ T → ∃ H M η, IsFlow S T B X H M η ∧ (∀ g, cut le (H g) = 0) ∧ (∀ v, cut le (M v) = 0) ∧ ∃ c : D.K.Prime → k,
      (∀ w ∉ S.primes, ch i (H (tau w)) - ch l (H (tau w)) = c w * (ch i (X (frob w)) - ch l (X (frob w)))) ∧ ∑ w ∈ T.primes \ S.primes, c w * θ (frob w) = 1 := by
  obtain ⟨Z, _, _, _, d, mul, cont, du, pD, tan⟩ := exists_dual (cut (R := k) le) cx unr pX
  let 𝒜 : Subalgebra k (D.K.G → k) := { carrier := {f | IsCont B f}, mul_mem' := IsCont.mul, add_mem' := IsCont.add, algebraMap_mem' := fun r => IsCont.const r }
  have I : HasCoordinatesIn 𝒜 X := fun φ => cx.map (φ.restrictScalars B)
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : D.K.G → Z × k →ₗ[k] k, ∀ g y, Θ g y = d g y.1 (pp l (X g)) + y.2 * (om i l (X g) * θ g) :=
    ⟨fun g => .coprod ((d g).flip (pp l (X g))) (.mulRight k (om i l (X g) * θ g)), fun _ _ => rfl⟩
  have P (a : MatrixVectorAlgebra n k) := truncation_productPolynomial_eq_zero le a en
  have cls (y) : IsCls S B fun g => Θ g y := by
    simp only [hΘ]
    refine ⟨IsCont.add (I.pp.pair (d · y.1) (cont _)) ((IsCont.const _).mul (IsCont.mul I.om hθ.cont)), fun g h => ?_, fun g h m => by simp [mul, P, unr h m, du h m, hθ.unr g h m]⟩
    simp only [mul _ _ _ _ (P _), map_mul, mul_productPolynomial_comm, hθ.conj g h, om, mul_comm (ch _ (X g)) (ch _ (X h))]; ring
  obtain ⟨N, hN⟩ : ∃ N : Submodule k (MatrixVectorAlgebra n k), ∀ b, b ∈ N ↔ cut le b = 0 ∧ b.y = 0 := ⟨LinearMap.ker (cut le).toLinearMap ⊓ LinearMap.ker MatrixVectorAlgebra.yL, fun _ => .rfl⟩
  choose N₁ N₂ using fun b : N => (hN b).1 b.2
  have z := finBasis k N
  filter_upwards [far_isLevel, (detects_far A).cls Θ cls fun y x m g => by simp only [hΘ, pD x m g, pθ x m g, pX x m g], eventually_all.2 fun j =>
    (detects_far A).cls (S := S) (A := B) (fun g => (d g).flip (z j).1) (fun y => ⟨cont y _, fun g h => by simp [mul, N₁, MatrixVectorAlgebra.central (N₂ _), add_comm],
      fun g h m => by simp [mul, N₁, unr h m, du h m]⟩) fun y x m g => by simp only [pD x m g]] with T lev e1 ez ST
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : D.K.Prime → k × N →ₗ[k] Z × k →ₗ[k] k, ∀ w u y, Φ w u y = u.1 * Θ (frob w) y + d (frob w) y.1 u.2 :=
    ⟨fun w => .coprod (.toSpanSingleton _ _ (Θ (frob w))) ((d (frob w)).flip.compl₁₂ N.subtype (.fst _ _ _)), fun _ _ _ => rfl⟩
  obtain ⟨u, u0, u1⟩ := exists_solution (T.primes \ S.primes) Φ (.snd _ _ _) fun y H => no (d · y.1) y.2 (mul _)
    (fun g b x x' => LinearMap.congr_fun (z.ext (f₁ := d g y.1 ∘ₗ N.subtype) (f₂ := 0) fun j => ez j y.1 (fun w m => by simpa [hΦ] using H w m (0, z j)) g g.2) ⟨b, (hN b).2 ⟨x, x'⟩⟩)
    fun g => (hΘ ..).symm.trans (e1 y (fun w m => by simpa [hΦ] using H w m (1, 0)) g g.2)
  obtain ⟨H, M, tan, H0, M0, old, hτ⟩ := tan T ST (fun w m => have m := Finset.mem_sdiff.1 m
      fresh_of_mem ((lev.1.mem _ (T.mem_primes.1 m.1)).resolve_left fun h => m.2 (Wild.mem h S)) m.2) (fun w => (u w).1 • pp l (X (frob w)) + (u w).2.1) (by simp [P, N₁])
    (fun w => by have := mul_productPolynomial_comm l 1 (X (frob w)); rw [one_mul, mul_one] at this; simp [mul_add, add_mul, MatrixVectorAlgebra.central (N₂ _), this]) fun y => by simpa [hΦ, hΘ] using u1 (y, 0)
  have τ (w) (m : w ∉ S.primes) : (H (tau w)).y = ((u w).1 • (X (frob w) * pp l (X (frob w)))).y := by
    by_cases c : w ∈ T.primes
    · simp [hτ w (by simp [c, m]), orderMul_smul, N₂]
    · simp [u0 w (by simp [c]), tan.unr _ (tau_unr c)]
  choose η hη using fun a : MatrixVectorAlgebra n k => exists_eta a (.X * pol a {l}ᶜ ^ 2)
  simp only [map_mul, Polynomial.aeval_X] at hη
  refine ⟨H, M, fun w => (u w).1 • η (X (frob w)), ⟨tan.mul, tan.cont, tan.unr, old, fun w m => by simp [u0 w m], fun w m => ?_⟩, H0, M0,
    fun w => (u w).1 * om i l (X (frob w)), fun w m => ?_, by simpa [hΦ, hΘ, mul_assoc] using u1 (0, 1)⟩
  · rw [τ w m, MatrixVectorAlgebra.smul_y, pp, hη]; simp [orderPolyShift, Finset.smul_sum, mul_smul]
  · rw [← ch_eq, ← ch_eq, τ w m]
    simp only [ch_eq, map_smul, map_mul, ch_pp_eq_prod_sub_sq _ ne, om, smul_eq_mul]; ring

end ArtinAllFields.EF.Rat.LinkedModules.EndColumn
