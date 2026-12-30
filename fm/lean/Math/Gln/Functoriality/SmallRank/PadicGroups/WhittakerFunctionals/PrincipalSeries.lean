import Gln.Functoriality.SmallRank.PadicGroups.WhittakerFunctionals.JacquetIntegrals
import Gln.Functoriality.SmallRank.PadicGroups.SmoothRepresentations.SchurLemmaHeisenberg
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
theorem genericWithUniqueness_principalSeries (ψ : AddChar (Fv F v) Circle) (𝔣 : Fam n v) (h : Function.Injective 𝔣.β.blk) : GenericWithUniqueness 𝔣 ψ := by
  intro i
  have : Subsingleton (𝔣.β.B i) := ⟨fun a b => Subtype.ext (h (a.2.trans b.2.symm))⟩
  have := (𝔣.δ i).irr.1
  obtain ⟨x, hx⟩ := exists_ne (0 : (𝔣.δ i).V)
  have sp : Submodule.span ℂ {x} = ⊤ := ((𝔣.δ i).irr.2 _ fun g y hy => by
    obtain ⟨c, hc⟩ := inSchur F v _ (𝔣.δ i) g fun g' => Units.ext (Matrix.ext fun a b => by
      simp only [Units.val_mul, mul_apply, Fintype.sum_subsingleton _ a, Subsingleton.elim b a, mul_comm])
    rw [hc]; exact Submodule.smul_mem _ c hy).resolve_left (by simpa using hx)
  have n0 : (𝔣.δ i).ip x x ≠ 0 := fun e => by simpa [e] using (𝔣.δ i).ip_pos x hx
  refine ⟨(𝔣.δ i).ip x, fun e => n0 (by rw [e]; rfl), fun u hu y => ?_, fun l _ => ⟨l x / (𝔣.δ i).ip x x,
    LinearMap.ext_on sp (by rintro _ rfl; simp [n0])⟩⟩
  have e : u = 1 := Units.ext (Matrix.ext fun a b => hu a b (Subsingleton.elim b a).le)
  have : supA u.val = 0 := Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
    if_neg fun k => k.ne (Subsingleton.elim a b)
  rw [this, e]; simp
theorem inJac_ps {ψ : AddChar (Fv F v) Circle} (hc : Continuous ψ) (hψ : ψ ≠ 1) (𝔣 : Fam n v)
    (h : Function.Injective 𝔣.β.blk) : InJac 𝔣 ψ := inJac hc hψ (genericWithUniqueness_principalSeries ψ 𝔣 h)
end WhittakerFunctionals
