import Gln.AnabelianGeometry.Foundations.LFunctions.GodementJacquet.HeckeEigenvalues
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Cv.GodementJacquetCoefficient
open WhittakerUnfolding B2
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ}
variable {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om} {pi : P ka K → Kˣ}
def EulerProductCoefficient (T : Finset (P ka K)) (la : P ka K → ℕ → Om) (i : ℤ) : Om := ∑ᶠ D ∈ {D : B.HDiv ka K | Off T D ∧ D.deg = i}, D.prod fun V n => la V n.toNat
def IO (T : Finset (P ka K)) (s : ℤˣ) (e : ℤ) (y : Fam ka K k) : Prop := IsAdelicFamily y ∧ dg y = e ∧ ∀ V ∉ T, Lo.Int V.1 (y V ^ (s : ℤ))
theorem deg_smul (s : ℤ) (D : B.HDiv ka K) : (s • D).deg = s * D.deg := map_zsmul (B.degHom ka K) s D
theorem ss (s : ℤˣ) : (s : ℤ) * s = 1 := by rcases Int.units_eq_one_or s with rfl | rfl <;> simp
theorem len_zero' {V : P ka K} {π : Kˣ} (s : ℤˣ) {c : GL (Fin k) K} : Lo.Len V.1 π (c ^ (s : ℤ)) 0 ↔ c ∈ Kx k V := by
  rw [len_zero]; rcases Int.units_eq_one_or s with rfl | rfl <;> simp <;> rfl
namespace HeckeEigenvalueFrame
variable (E : HeckeEigenvalueFrame gen K0 om ψ pi)
include E
theorem IO_mul_iff_of_mem_Kx {T : Finset (P ka K)} {s : ℤˣ} {e : ℤ} {y h : Fam ka K k} (hh : ∀ V, h V ∈ Kx k V) : IO T s e (y * h) ↔ IO T s e y := by
  refine and_congr (ad_mul_iff (ad_of_forall_mem_Kx hh)) (and_congr (by rw [degree_mul_of_mem_Kx y hh]) (forall₂_congr fun V _ => ⟨fun a => ?_, fun a => ?_⟩))
  · obtain ⟨n, a⟩ := E.int_len a; exact ((len_K s (hh V)).1 a).1
  · obtain ⟨n, a⟩ := E.int_len a; exact ((len_K s (hh V)).2 a).1
variable (T : Finset (P ka K)) {J : P ka K → Subgroup (GL (Fin k) K)} (hJ : ∀ V ∉ T, J V = Kx k V) (hJ' : ∀ V, J V ≤ Kx k V) (s : ℤˣ) (la : P ka K → ℕ → Om)
  {H : Fam ka K k → Om} (hH : IsRightInvariantUnder₆ (Subgroup.pi Set.univ J) H)
  (hE : ∀ V ∉ T, ∀ n g, ∑ᶠ (c : GL (Fin k) K ⧸ Kx k V) (_ : Lo.Len V.1 (pi V) (c.out ^ (s : ℤ)) n), H (g * Pi.mulSingle V c.out) = la V n * H g)
include hJ hJ' hH hE
theorem inner (e : ℤ) : {x : XX J | (∀ V ∈ T, x V = (1 : GL (Fin k) K)) ∧ IO T s e (ou x)}.Finite ∧
    ∀ g, ∑ᶠ x ∈ {x : XX J | (∀ V ∈ T, x V = (1 : GL (Fin k) K)) ∧ IO T s e (ou x)}, H (g * ou x) = EulerProductCoefficient T la (s * e) * H g := by
  have := E.fr.1
  have fD : {D : B.HDiv ka K | Off T D ∧ D.deg = s * e}.Finite := ((FunctionFieldLFunctionRoots.functionFieldDivisorFiniteness_holds ka K E.fr.2.1).1 (s * e)).subset fun D hD => ⟨hD.1.1, hD.2⟩
  let W : B.HDiv ka K → Set (XX J) := fun D => {x | ∀ V, if V ∈ D.support then Lo.Len V.1 (pi V) ((x V).out ^ (s : ℤ)) (D V).toNat else x V = (1 : GL (Fin k) K)}
  have c : ∀ D, Off T D → (W D).Finite ∧ ∀ g, ∑ᶠ x ∈ W D, H (g * ou x) = (D.prod fun V n => la V n.toNat) * H g := fun D hD =>
    core (fun V c => Lo.Len V.1 (pi V) (c ^ (s : ℤ)) (D V).toNat) (fun V => la V (D V).toNat) hH D.support fun V hV => by
      have : V ∉ T := fun a => Finsupp.mem_support_iff.1 hV (hD.2 V a)
      rw [hJ V this]
      exact ⟨E.len_fin s V _, hE V this _⟩
  have l : ∀ D, ∀ x ∈ W D, ∀ V, Lo.Len V.1 (pi V) (ou x V ^ (s : ℤ)) (D V).toNat := fun D x hx V => by
    have := hx V
    split_ifs at this with h
    · exact this
    · rw [Finsupp.notMem_support_iff.1 h]; exact (len_zero' s).2 (hJ' V (out_one.2 this))
  have dd : ∀ D, 0 ≤ D → ∀ x ∈ W D, IsAdelicFamily (ou x) ∧ dg (ou x) = s * D.deg := fun D hD x hx => by
    have a : IsAdelicFamily (ou x) := ad_of D.support fun V hV => (len_zero' s).1 (by simpa [Finsupp.notMem_support_iff.1 hV] using l D x hx V)
    refine ⟨a, ?_⟩
    rw [E.dg_eq_deg_of_valuation_det a ((s : ℤ) • D), deg_smul]
    intro V
    rw [len_val s (l D x hx V), Int.toNat_of_nonneg (hD V)]; rfl
  have u : {x : XX J | (∀ V ∈ T, x V = (1 : GL (Fin k) K)) ∧ IO T s e (ou x)} = ⋃ D ∈ {D : B.HDiv ka K | Off T D ∧ D.deg = s * e}, W D := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      have : ∀ V, ∃ n, Lo.Len V.1 (pi V) (ou x V ^ (s : ℤ)) n ∧ (ou x V ∈ Kx k V → n = 0) := fun V => by
        by_cases a : ou x V ∈ Kx k V
        · exact ⟨0, (len_zero' s).2 a, fun _ => rfl⟩
        · obtain ⟨n, b⟩ := E.int_len (h4 V fun c => a (hJ' V (out_one.2 (h1 V c))))
          exact ⟨n, b, fun c => (a c).elim⟩
      choose n hn hn' using this
      let D : B.HDiv ka K := Finsupp.ofSupportFinite (fun V => (n V : ℤ)) (h2.subset fun V hV a => hV (by simp [hn' V a]))
      have hD : ∀ V, D V = n V := fun _ => rfl
      have hx : x ∈ W D := fun V => by
        split_ifs with h
        · simpa [hD, ou] using hn V
        · by_cases a : V ∈ T
          · exact h1 V a
          · have : n V = 0 := by simpa [hD] using Finsupp.notMem_support_iff.1 h
            exact out_one.1 ((hJ V a).ge ((len_zero' s).1 (this ▸ hn V)))
      have h0 : 0 ≤ D := fun V => by simp [hD]
      refine ⟨D, ⟨⟨h0, fun V a => by simp [hD, hn' V (hJ' V (out_one.2 (h1 V a)))]⟩, ?_⟩, hx⟩
      rw [← h3, (dd D h0 x hx).2, ← mul_assoc, ss, one_mul]
    · rintro ⟨D, ⟨h1, h2⟩, hx⟩
      refine ⟨fun V a => by simpa [h1.2 V a] using hx V, (dd D h1.1 x hx).1, ?_, fun V _ => (l D x hx V).1⟩
      rw [(dd D h1.1 x hx).2, h2, ← mul_assoc, ss, one_mul]
  rw [u]
  refine ⟨fD.biUnion fun D hD => (c D hD.1).1, fun g => ?_⟩
  rw [finsum_mem_biUnion _ fD fun D hD => (c D hD.1).1, EulerProductCoefficient, finsum_mem_mul]
  · exact finsum_mem_congr rfl fun D hD => (c D hD.1).2 g
  · intro D hD D' hD' ne
    refine Set.disjoint_left.2 fun x hx hx' => ne (Finsupp.ext fun V => ?_)
    have := valuation_zpow_injective₃ (E.hp V).1 ((len_val s (l D x hx V)).symm.trans (len_val s (l D' x hx' V)))
    rw [Int.toNat_of_nonneg (hD.1.1 V), Int.toNat_of_nonneg (hD'.1.1 V)] at this
    exact mul_left_cancel₀ s.ne_zero this

theorem euler (e : ℤ) (hF : IsRightInvariantFiniteSupport (Subgroup.pi Set.univ J) fun y => if IO T s e y then H y else 0) :
    CosetSum₅ (Subgroup.pi Set.univ J) (fun y => if IO T s e y then H y else 0) =
      CosetSum₅ (Subgroup.pi Set.univ J) fun y => if ∀ V ∉ T, y V ∈ Kx k V then EulerProductCoefficient T la (s * (e - dg y)) * H y else 0 := by
  rw [(Sm_pi_eq_finsum hF.1).1, (Sm_pi_eq_finsum (J := J) _).1, fib (fun (x : XX J) (V) => if V ∈ T then x V else ((1 : GL (Fin k) K) : _ ⧸ J V)) _ ((Sm_pi_eq_finsum hF.1).2.1 hF)]
  swap
  · intro g h hh
    have : ∀ V, h V ∈ Kx k V := fun V => hJ' V (hh V trivial)
    simp only [degree_mul_of_mem_Kx g this, hH g h hh, Pi.mul_apply, mul_mem_cancel_right (this _)]
  refine finsum_congr fun b => ?_
  by_cases hb : ∀ V ∉ T, ou b V ∈ Kx k V
  swap
  · rw [if_neg hb]
    refine finsum_eq_zero_of_forall_eq_zero fun x => finsum_eq_if.trans (if_neg fun hx => hb fun V hV => hJ' V (out_one.2 ?_))
    rw [← hx]; exact if_neg hV
  rw [if_pos hb]
  have b1 : ∀ V ∉ T, b V = (1 : GL (Fin k) K) := fun V hV => out_one.1 ((hJ V hV).ge (hb V hV))
  let g : Fam ka K k := fun V => if V ∈ T then ou b V else 1
  have ag : IsAdelicFamily g := ad_of T fun V hV => by simp [g, hV]
  have gb : ∀ V, (g V)⁻¹ * ou b V ∈ J V := fun V => by
    by_cases a : V ∈ T
    · simp [g, a]
    · simpa [g, a, ou] using out_one.2 (b1 V a)
  have dgb : dg (ou b) = dg g := by rw [← degree_mul_of_mem_Kx g (h := g⁻¹ * ou b) fun V => hJ' V (gb V), mul_inv_cancel_left]
  rw [← hH.eq gb, dgb, ← (E.inner T hJ hJ' s la hH hE _).2 g]
  let m : XX J → XX J := fun x V => if V ∈ T then b V else x V
  have hm : ∀ x : XX J, (∀ V ∈ T, x V = (1 : GL (Fin k) K)) → ∀ V, ((g * ou x) V)⁻¹ * ou (m x) V ∈ J V := fun x hx V => by
    by_cases a : V ∈ T
    · simpa [g, m, ou, a] using out_one.2 (hx V a)
    · simp [g, m, ou, a]
  have hi : ∀ x : XX J, (∀ V ∈ T, x V = (1 : GL (Fin k) K)) → (IO T s e (ou (m x)) ↔ IO T s (e - dg g) (ou x)) := fun x hx => by
    have := E.IO_mul_iff_of_mem_Kx (T := T) (s := s) (e := e) (y := g * ou x) (h := (g * ou x)⁻¹ * ou (m x)) fun V => hJ' V (hm x hx V)
    rw [mul_inv_cancel_left] at this
    rw [this, IO, IO, ad_mul_iff' ag]
    refine and_congr_right fun a => and_congr (by rw [E.dg_mul_of_isAdelicFamily ag a]; omega) (forall₂_congr fun V hV => by simp [g, hV])
  symm
  refine (finsum_mem_eq_of_bijOn (g := fun x => H (ou x)) (t := {x | (fun V => if V ∈ T then x V else ((1 : GL (Fin k) K) : _ ⧸ J V)) = b ∧ IO T s e (ou x)}) m
    ⟨fun x hx => ⟨funext fun V => ?_, (hi x hx.1).2 hx.2⟩, fun x hx y hy h => funext fun V => ?_, fun x hx => ?_⟩ fun x hx => hH.eq (hm x hx.1)).trans ?_
  · by_cases a : V ∈ T <;> simp [m, a, b1]
  · by_cases a : V ∈ T
    · rw [hx.1 V a, hy.1 V a]
    · simpa [m, a] using congrFun h V
  · have e1 : m (fun V => if V ∈ T then ((1 : GL (Fin k) K) : _ ⧸ J V) else x V) = x := funext fun V => by
      by_cases a : V ∈ T <;> simp [m, a, ← hx.1]
    exact ⟨_, ⟨fun V a => if_pos a, (hi _ fun V a => if_pos a).1 (e1.symm ▸ hx.2)⟩, e1⟩
  · refine finsum_congr fun x => ?_
    by_cases a : IO T s e (ou x) <;> simp [a]
end HeckeEigenvalueFrame

theorem eulerProduct_coefficient_eq_pow_mul_LS (T : Finset (P ka K)) (r : Om) (m : ℕ) (A : Sat ka K Om) (i : ℤ) :
    EulerProductCoefficient T (fun V n => r ^ (m * V.deg * n) * FunctionFieldLFunctionRoots.hC (A V) n) i = if 0 ≤ i then r ^ (m * i.toNat) * PartialLSeriesCoeff T A i.toNat else 0 := by
  have dn : ∀ D : B.HDiv ka K, 0 ≤ D → D.deg = (∑ V ∈ D.support, V.deg * (D V).toNat : ℕ) := fun D hD => by
    push_cast
    exact Finset.sum_congr rfl fun V _ => by rw [Int.toNat_of_nonneg (hD V), mul_comm]
  split_ifs with h
  · lift i to ℕ using h
    rw [Int.toNat_natCast]
    refine Eq.trans ?_ (mul_finsum_mem (s := {D : B.HDiv ka K | Off T D ∧ D.deg = i}) _ _).symm
    refine finsum_mem_congr rfl fun D hD => ?_
    have : i = _ := Nat.cast_injective (hD.2.symm.trans (dn D hD.1.1))
    rw [Finsupp.prod_mul, this, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
    simp only [mul_assoc]; rfl
  · refine finsum_mem_of_eqOn_zero fun D hD => (h ?_).elim
    rw [← hD.2, dn D hD.1.1]; positivity
end PadicSections.G.FunctionFieldLanglands.Cv.GodementJacquetCoefficient
